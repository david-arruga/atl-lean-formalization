import ATL.Complexity.SATValidation

/-! Compare the actual tape transitions to the dependent parser.
Check every visited cell on success and the cursor of the header reader. -/
open ATL.Complexity ATL.Encoding

private def trial {n a : Nat} (m : Machine n a) (w : Word) (limit : Nat)
    (expected : Bool) (cursor : Nat) (pad : Bool) : IO Nat := do
  let mut c := m.initial w
  let mut t := 0
  let mut lo := 0
  let mut hi := 0
  while t < limit && (m.answer c.control).isNone do
    c := m.tick c
    lo := min lo c.head
    hi := max hi c.head
    t := t+1
  unless m.answer c.control == some expected do throw (IO.userError s!"decision {w}")
  if expected then
    unless c.head == cursor && (pad || t == cursor) do throw (IO.userError "cursor")
    for j in [:(hi-lo).toNat+1] do
      let i := lo+j
      let cell := if pad && i == -2 then Symbol.input true
        else if pad && i == -1 then .input false else Machine.initialTape w i
      unless c.tape i == cell do throw (IO.userError s!"changed cell {i}")
  return t

private def check (w : Word) : IO (Nat × Nat) := do
  let r := HeaderSequence.read 2 w
  let _ ← trial (HeaderSequence.machine 9 2) w (w.length+1) r.isSome
    (w.length-(r.getD []).length) false
  let ok := (SATInput.parse w).isSome
  let t ← trial SATValidation.machine w (min 100000 (SATValidation.budget w.length))
    ok w.length true
  return (ok.toNat,t)

def main : IO Unit := do
  let mut valid := 0
  let mut peak := 0
  for n in [:10] do
    for i in [:2^n] do
      let w := (List.range n).map (fun j => Nat.testBit i j)
      let (v,t) ← check w
      let accepted := ["10100000","110100000","101100000","101100001"]
      unless (v == 1) == accepted.any (fun s => s.toList.map (· == '1') == w) do
        throw (IO.userError s!"unexpected word {w}")
      valid := valid+v
      peak := max peak t
  unless valid == 4 do throw (IO.userError s!"short words {valid}")
  IO.println s!"words=1023 valid={valid} peak={peak}"
  let a := "00010"
  let sig := "1101110"
  let mut cuts := 0
  for body in [a,"001"++a,"010"++a++a,"01100"++a,"10011"++a,"10101"++a++a] do
    let w := (sig++body).toList.map (· == '1')
    unless (← check w).1 == 1 do throw (IO.userError "constructor")
    for i in [:w.length] do
      unless (← check (w.take i)).1 == 0 do throw (IO.userError "truncation")
      cuts := cuts+1
    for bit in [true,false] do
      unless (← check (w ++ [bit])).1 == 0 do throw (IO.userError "trailing")
  for body in ["00011","110","111","0110","10100"++a] do
    unless (← check ((sig++body).toList.map (· == '1'))).1 == 0 do
      throw (IO.userError "malformed body")
  IO.println s!"constructors=6 cuts={cuts} trailing=12 malformed=5"
