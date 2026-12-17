import ATL.Complexity.SATReadback

/-! Inspect the actual first halt. Expected intervals and continuations
are written independently of the tree and instruction encoders. -/
open ATL ATL.Encoding ATL.Complexity

private def bits (s : String) : Word := s.toList.map (· == '1')

private def check (body : String) (ranges : List (Nat × Nat)) (raw unique : Nat)
    (required : List String) : IO Unit := do
  let w := bits ("1101110" ++ body)
  let some x := SATInput.parse w | throw (IO.userError "bad fixture")
  let m := SATPrepare.machine
  let mut c := m.initial w
  let mut t := 0
  while t < 100000 && (m.answer c.control).isNone do
    c := m.tick c
    t := t+1
  unless m.answer c.control == some true && c.head == w.length do
    throw (IO.userError "preparation")
  let js := SATReadback.addresses c.tape c.head.toNat
  let observed := js.map fun i => (i,SATIntervals.stop 2 3 w i)
  unless observed == ranges do throw (IO.userError s!"ranges {observed}")
  let xs := SATReadback.entries c.tape c.head.toNat
  let ys := xs.eraseDups
  unless xs.length == raw && ys.length == unique && required.all (fun s => ys.contains (bits s))
      && ys == (TypeElimination.closure x.tree).map SATIntervals.payload do
    throw (IO.userError s!"closure {xs.length} {ys.length}")
  IO.println s!"bits={w.length} intervals={observed} raw={raw} unique={unique}"

def main : IO Unit := do
  let a := "00010"
  let x := "01100" ++ a
  let g := "10001" ++ a
  let u := "10110" ++ g ++ a
  check ("001001" ++ a) [(7,18),(10,18),(13,18)] 4 3 [a,"001" ++ a,"001001" ++ a]
  check ("010" ++ x ++ x) [(7,30),(10,20),(15,20),(20,30),(25,30)] 10 6 [x]
  check ("010" ++ g ++ "01101" ++ g)
    [(7,35),(10,20),(15,20),(20,35),(25,35),(30,35)] 16 8 ["01101" ++ g]
  check u [(7,27),(12,22),(17,22),(22,27)] 12 10
    ["01110" ++ u,"00101110" ++ u,"01101" ++ g,"00101101" ++ g]
