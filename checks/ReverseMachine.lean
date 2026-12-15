import ATL.Complexity.BooleanCore
import ATL.Complexity.AtomCopies

/-! Run actual finite controls. For atom assembly the test harness
supplies the row addresses. No time for locating them is inferred. -/
open ATL.Complexity ATL.Encoding ATL.Complexity.DecisionLink

private def bits (s : String) := s.toList.map (· == '1')
private def word (n k : Nat) := (List.range n).reverse.map k.testBit

private def checkCall {n : Nat} (m : Machine n 21) (i : Int) (s : Tape 21)
    (limit : Nat) (ok : Bool) (j : Int) (target : Tape 21) (exactTicks := true) : IO Nat := do
  let mut c : Config n 21 := ⟨m.start,i,s⟩
  let mut ticks := 0
  let mut lo := min i (-4)
  let mut hi := max i j
  while ticks < limit && (m.answer c.control).isNone do
    c := m.tick c
    ticks := ticks+1
    lo := min lo c.head
    hi := max hi c.head
  unless m.answer c.control == some ok && c.head == j && (!exactTicks || ticks == limit) do
    throw (IO.userError s!"from {i} expected {j} at {limit}, got {c.head} at {ticks}")
  for k in [:(hi-lo).toNat+1] do
    let pos := lo+k
    unless c.tape pos == target pos do throw (IO.userError s!"cell {pos} at tick {ticks}")
  return ticks

private def indexed (w : Word) (js : List Nat) : Tape 21 := fun i =>
  if i < -2 then .blank
  else if i == -2 then .input true
  else if i == -1 then .input false
  else match w[i.toNat]? with
    | none => .blank
    | some b => if js.contains i.toNat then .work (if b then 11 else 10) else .input b

private def stack (s : Tape 21) (rows : List Word) : Tape 21 :=
  let xs := rows.flatMap (fun w => w.map (Symbol.input (extra := 21)) ++ [.work 2])
  fun i => if i < -3 then xs.reverse[(-4-i).toNat]?.getD .blank else s i

-- Only the two Boolean cases are invoked by the diagnostic.
private def unused : OperatorSwitch.Body := ⟨1,DecisionSeq.stop 21 false⟩
private abbrev testSwitch := OperatorSwitch.machine
  (BooleanCore.table ⟨unused,unused,unused,unused⟩)

private def booleans : IO Unit := do
  let mut unary := 0
  let mut binary := 0
  let neg := indexed (bits "101010011000010000") [11,14]
  let disj := indexed (bits "1010100110001000000000") [11,14,18]
  for q in [1:7] do
    let tail := [word q 5]
    for v in [:2^q] do
      let a := word q v
      let h := 2*(q+1)
      let _ ← checkCall testSwitch 11 (stack neg (a :: tail)) (2*h+2*11+11+6)
        true 11 (stack neg (a.map Bool.not :: tail))
      unary := unary+1
      if q ≤ 4 then
        for u in [:2^q] do
          let b := word q u
          let t := 3*(q+1)+q*(2*q+3)+q+(q+1)+5+2*11+8+6
          let _ ← checkCall testSwitch 11 (stack disj (a :: b :: tail)) t true 11
            (stack disj (List.zipWith Bool.or a b :: tail))
          binary := binary+1
  IO.println s!"neg={unary} disj={binary} synthetic stacks with lower sentinel"

-- Every leaf returns immediately here, so all six tag paths can be timed.
private def idle : OperatorSwitch.Body := ⟨1,DecisionSeq.stop 21 true⟩
private abbrev dry := MarkedLoop.driver (OperatorSwitch.machine ⟨idle,idle,idle,idle,idle,idle⟩)

private def walk (w : Word) (js : List Nat) : IO Unit := do
  unless GameScan.valid w do throw (IO.userError "bad fixture")
  let s := indexed w js
  let t ← checkCall ProgramMarks.prepare 0 (Machine.initialTape w) 200000 true w.length s false
  let u ← checkCall IndexedCall.machine 0 (Machine.initialTape w)
    (t+w.length+5+3*js.length) true (-3) s
  let _ ← checkCall dry w.length s (w.length+3+9*js.length) true (-3) s
  let mut i := w.length
  for j in js.reverse do
    let _ ← checkCall PreviousMark.machine i s (i-j+1) true j s
    i := j
  let _ ← checkCall PreviousMark.machine i s (i+4) false (-3) s
  IO.println s!"N={w.length} L={js.length} prepare={t} total={u} walk={u-t}"

private def labels (q : Nat) : IO Unit := do
  let width := indexWidth q
  let header := bits "1010" ++ List.replicate q true ++ [false] ++ word width 0
  let truth := (List.range q).map fun i => i%3 == 0
  let rows := truth.flatMap fun b => [b,true,false] ++ word width 0
  let j := header.length+rows.length
  let w := header ++ rows ++ bits "0000"
  let s := indexed w [j]
  unless GameScan.valid w do throw (IO.userError "bad rows")
  let _ ← checkCall (StackPush.machine RegionTape.sep) (-3) s 3 true (-3) (stack s [[]])
  let mut acc := []
  let mut ticks := 3
  for i in (List.range q).reverse do
    let pos := header.length+i*(width+3)
    let out := truth[i]! :: acc
    let t ← checkCall CopyLabel.machine pos (stack s [acc]) (2*(acc.length+1)+2*pos+13)
      true pos (stack s [out])
    ticks := ticks+t
    acc := out
  unless acc == truth do throw (IO.userError "copy order")
  IO.println s!"q={q} copiesPlusSeparator={ticks}"

-- Test-only orchestration of ¬a ∨ b. This supplies the row addresses
-- and reads the final region externally. It does not implement either task.
private def chain (q start : Nat) : IO Bool := do
  let width := indexWidth q
  let header := bits "10110" ++ List.replicate q true ++ [false] ++ word width start
  let rows := (List.range q).flatMap fun i => [i%2 == 0,i%3 == 1,true,false] ++ word width 0
  let j := header.length+rows.length
  let w := header ++ rows ++ bits "01000100000001"
  let js := [j,j+3,j+6,j+10]
  let s := indexed w js
  unless GameScan.valid w do throw (IO.userError "bad chain")
  let mut tape := s
  let mut cursor := w.length
  -- Carry the actual output of each call into the next call.
  let run {n : Nat} (m : Machine n 21) (i : Nat) (t : Tape 21) (answer : Bool)
      (dest : Int) : IO (Tape 21) := do
    let mut c : Config n 21 := ⟨m.start,i,t⟩
    let mut ticks := 0
    while ticks < 5000 && (m.answer c.control).isNone do
      c := m.tick c
      ticks := ticks+1
    unless m.answer c.control == some answer && c.head == dest do
      throw (IO.userError s!"chain at {i}")
    return c.tape
  for pos in js.reverse do
    tape ← run PreviousMark.machine cursor tape true pos
    cursor := pos
    if pos == j+10 || pos == j+6 then
      let a := if pos == j+10 then 1 else 0
      let push := StackPush.machine RegionTape.sep
      let mut c : Config 4 21 := ⟨push.start,-3,tape⟩
      for _ in [:2*(q+1)+3] do
        if (push.answer c.control).isSome then break
        c := push.tick c
      unless push.answer c.control == some true && c.head == -3 do
        throw (IO.userError "separator")
      tape := c.tape
      for i in (List.range q).reverse do
        let src := header.length+i*(width+4)+a
        tape ← run CopyLabel.machine src tape true src
    else
      tape ← run testSwitch pos tape true pos
  tape ← run PreviousMark.machine cursor tape false (-3)
  let truth := (List.range q).map fun i => !(i%2 == 0) || i%3 == 1
  let target := stack s [truth]
  for k in [:w.length+2*q+9] do
    let i := (k : Int) - (2*q+8 : Nat)
    unless tape i == target i do throw (IO.userError s!"chain cell {i}")
  unless truth[start]! == modelCheck w do throw (IO.userError "reference disagreement")
  return truth[start]!

-- Three atoms and three states, with one, three and two available actions.
-- The two-bit successors are all in range. Expected offsets are literal.
private def ragged : IO Unit := do
  let header := bits "101110111010"
  let rows := [bits "1011000",bits "0111110000110",bits "1101101001"]
  let offsets := [12,19,32]
  let j := 42
  for a in [:3] do
    let w := header ++ rows.flatten ++ bits "000" ++ word 2 a
    let some x := decodeGame w | throw (IO.userError "ragged decode")
    let s := indexed w [j]
    let _ ← checkCall ProgramMarks.prepare 0 (Machine.initialTape w) 200000 true w.length s false
    let mut acc := []
    for i in [2,1,0] do
      let pos := offsets[i]!+a
      if hi : i < x.states.val then
        if ha : a < x.atoms.val then
          unless LabelAddress.address x ⟨i,hi⟩ ⟨a,ha⟩ == pos do
            throw (IO.userError "ragged offset")
        else throw (IO.userError "atom count")
      else throw (IO.userError "state count")
      let out := rows[i]![a]! :: acc
      let _ ← checkCall CopyLabel.machine pos (stack s [acc]) (2*(acc.length+1)+2*pos+13)
        true pos (stack s [out])
      acc := out
    unless acc[2]! == modelCheck w do throw (IO.userError "ragged truth")
  IO.println "unequal row lengths 7,13,10: 9 addresses"

def main : IO Unit := do
  ragged
  booleans
  let base := bits "10101001100"
  walk (base ++ bits "0000") [11]
  walk (base ++ bits "01000100000000") [11,14,17,21]
  walk (base ++ bits "1000101100000010000") [11,15,19,23,26]
  walk (bits "11010110001101110000111110101011100000") [29,34]
  for w in [[],base,base ++ bits "110",base ++ bits "001",base ++ bits "00000"] do
    let mut c := IndexedCall.machine.initial w
    let mut t := 0
    while t < 200000 && (IndexedCall.machine.answer c.control).isNone do
      c := IndexedCall.machine.tick c
      t := t+1
    unless IndexedCall.machine.answer c.control == some false do throw (IO.userError "invalid")
  IO.println "malformed=5"
  for q in [1,2,3,4,5,8,9,16,17] do labels q
  let mut yes := 0
  for q in [1:7] do
    for start in [:q] do
      if ← chain q start then yes := yes+1
  IO.println s!"chains=21 true={yes} false={21-yes}"
