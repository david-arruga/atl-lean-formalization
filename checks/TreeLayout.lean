import ATL.Complexity.TreeMeasured

/-! Inspect every scalar field and every mask bit, including dead
words in live rows and both repeated copies of one subtree. -/
open ATL ATL.Complexity

private def junk : PrefixImage.Image :=
  ⟨37,fun i => 70+i,fun i => 90+i,fun j i => 100+20*j+i⟩

private def check (k a : Nat) : IO Unit := do
  let c := Vector.ofFn fun i : Fin k => a.testBit i.val
  let b := c.map (!·)
  let child : InputFormula k 3 := .next b (.atom 2)
  let f : InputFormula k 3 := .until c (.disj child child) (.always b (.neg (.atom 1)))
  let time := 5*9+(4*k+2)*4+1
  let some z := TreeCompile.run junk f time | throw (IO.userError "timeout")
  unless z.size == 9 && (TreeCompile.run junk f (time-1)).isNone do
    throw (IO.userError "final test")
  for j in [:12] do
    let tag := (#[5,2,3,0,3,0,4,1,0][j]?).getD (junk.tags j)
    let data := (#[0,0,2,2,4,2,6,0,1][j]?).getD (junk.data j)
    unless z.tags j == tag && z.data j == data do throw (IO.userError "field")
    for i in [:k+3] do
      let expect := if i < k && tag >= 3 && tag <= 5 then
        (if j == 0 then a.testBit i else !(a.testBit i)).toNat else junk.masks j i
      unless z.masks j i == expect do throw (IO.userError s!"mask {k} {j} {i}")
    let r := WordPath.execute (PrefixFetch.cpu z j) 5 (PrefixFetch.start z)
    match r.pc with
    | .ready =>
      unless j < 9 && r.f.i == 8-j && r.f.src == z.tags (8-j) &&
          r.f.dst == z.data (8-j) do throw (IO.userError "fetch")
    | .done => if j < 9 then throw (IO.userError "early stop")
    | _ => throw (IO.userError "live")

def main : IO Unit := do
  let mut count := 0
  for k in [:8] do
    for a in [:2^k] do
      check k a
      count := count+1
  IO.println s!"trees={count} live={9*count} sentinel={3*count}"
