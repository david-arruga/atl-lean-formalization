import ATL.Complexity.NavigationCriterion

/-! Independent bit fixtures for indexed atom sampling and final
readout. Only the multi-row diagnostic supplies inter-row cursors. -/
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

private def unary (n : Nat) := List.replicate n true ++ [false]

private def fixture (p a : Nat) : IO (Nat × Nat) := do
  let header := bits "10" ++ unary p ++ bits "111010"
  let labels := fun i => (List.range p).map fun k => (i+k)%3 == 0
  let rows := [labels 0 ++ bits "1000",labels 1 ++ bits "1110000110",labels 2 ++ bits "1101001"]
  let offset := [header.length,header.length+p+4,header.length+2*p+14]
  let front := header ++ rows.flatten
  let atom := bits "000" ++ word (indexWidth p) a
  let w := front ++ bits "010" ++ atom ++ bits "1001" ++ atom
  let j := front.length+3
  let k := j+atom.length
  let s := indexed w [front.length,j,k,k+4]
  unless GameScan.valid w do throw (IO.userError "bad fixture")
  let lower := [bits "101",bits "001"]
  let mut mx := 0
  for tag in [j,k+4] do
    let t ← checkCall FirstAtom.machine tag (stack s lower)
      (FirstAtom.budget w.length 8) true tag (stack s ([((labels 0)[a]!)] :: lower)) false
    mx := max mx t
  let mut acc := []
  let mut total := 0
  let fenced := fun i : Int => if i == (j : Int)+2 then Symbol.work 5 else s i
  for i in [2,1,0] do
    let row := offset[i]!
    let out := (labels i)[a]! :: acc
    let width := indexWidth p
    let expected := (a+1)*(2*(j+2-row)+2*width+3)+2*width+2-a*(a+1)
    let before := stack fenced (acc :: lower)
    let _ ← checkCall LabelControl.machine row before expected true (row+a : Nat) before
    let ticks := expected+2*(acc.length+1+8)+2*(row+a)+13
    let _ ← checkCall RowSample.machine row before ticks true (row+a : Nat)
      (stack fenced (out :: lower))
    total := total+ticks
    acc := out
  unless acc == (List.range 3).map (fun i => (labels i)[a]!) do
    throw (IO.userError "region order")
  return (mx,total)

private def readout (q start : Nat) (truth : Word) : IO Nat := do
  let width := indexWidth q
  let header := bits "1010" ++ unary q
  let rows := truth.flatMap fun b => [b,true,false] ++ word width 0
  let front := header ++ word width start ++ rows
  let w := front ++ bits "0000"
  let s := indexed w [front.length]
  unless GameScan.valid w && modelCheck w == truth[start]! do
    throw (IO.userError "invalid readout fixture")
  let cut := header.length+width
  let target := fun i : Int =>
    if i == (cut : Int) then Symbol.blank
    else if i == (header.length : Int)-1 then Symbol.work 5 else s i
  let head := -4-(q : Int)+start+1
  checkCall RegionAnswer.machine (-3) (stack s [truth]) (20*(w.length+2)^2)
    truth[start]! head (stack target [truth]) false

-- These end-to-end fixtures use one state and only Boolean operators.
-- The other branches are unreachable on the fixtures. No general
-- model-checking correctness claim is made for this test control.
private def unused : OperatorSwitch.Body := ⟨1,DecisionSeq.stop 21 false⟩
private abbrev testBody := OperatorSwitch.machine
  (BooleanCore.table ⟨⟨_,FirstAtom.machine⟩,unused,unused,unused⟩)
private abbrev testMachine := DecisionSeq.follow (AlphabetLift.extend 12 WordValidator.machine)
  (StackCriterion.machine testBody RegionAnswer.machine)

private def endToEnd : IO Unit := do
  let mut count := 0
  let mut yes := 0
  let mut mx := 0
  for p in [1,2,3,5,9] do
    let a := bits "000" ++ word (indexWidth p) 0
    let b := bits "000" ++ word (indexWidth p) (p-1)
    for x in [false,true] do
      for y in [false,true] do
        let valuation := (List.range p).map (fun i => if i == 0 then x else y)
        let game := bits "10" ++ unary p ++ bits "100" ++ valuation ++ bits "100"
        for (f,truth) in [(a,x),(bits "001" ++ b,!(valuation.getLast!)),
            (bits "010001" ++ a ++ b,(!x || valuation.getLast!))] do
          let w := game ++ f
          unless GameScan.valid w && modelCheck w == truth do
            throw (IO.userError "reference on singleton")
          let mut c := testMachine.initial w
          let mut t := 0
          while t < 200000 && (testMachine.answer c.control).isNone do
            c := testMachine.tick c
            t := t+1
          unless testMachine.answer c.control == some truth do
            throw (IO.userError s!"singleton at {w}")
          count := count+1
          mx := max mx t
          if truth then yes := yes+1
  IO.println s!"singleton={count} yes={yes} no={count-yes} max={mx}"

def main : IO Unit := do
  endToEnd
  let mut count := 0
  let mut longest := 0
  let mut samples := 0
  for p in [1,2,3,4,5,8,9,16,17] do
    for a in [:p] do
      let (u,v) ← fixture p a
      longest := max longest u
      samples := max samples v
      count := count+1
  IO.println s!"fields={count} first={2*count} lookups={3*count} samples={3*count} maxFirst={longest} maxThree={samples}"
  let mut total := 0
  let mut yes := 0
  let mut mx := 0
  for q in [1,2,3,4,5,8,9,16,17] do
    for start in [:q] do
      for b in [true,false] do
        let truth := (List.range q).map fun i => if i == start then b else !b
        let t ← readout q start truth
        total := total+1
        if b then yes := yes+1
        mx := max mx t
  IO.println s!"readouts={total} yes={yes} no={total-yes} max={mx}"
