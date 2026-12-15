import ATL.Complexity.RowHandoff

/-! Run actual decision-machine ticks, stopping at the first flagged
control. The independent index fixtures use a small explicit width table. -/
open ATL.Complexity ATL.Encoding

private def unary (n : Nat) := List.replicate n true ++ [false]
private def code (d v : Nat) := (List.range d).reverse.map v.testBit

private def trial (w : Word) (expected : Option Word) (preserve : Bool) : IO Nat := do
  let m := GamePrefix.machine
  let start := m.initial w
  let mut c := start
  let mut ticks := 0
  let mut lo := 0
  let mut hi := 0
  for _ in [:16*(w.length+2)^2] do
    if (m.answer c.control).isSome then break
    c := m.tick c
    ticks := ticks+1
    lo := min lo c.head
    hi := max hi c.head
  unless m.answer c.control == some expected.isSome && GamePrefix.parse w == expected do
    throw (IO.userError s!"answer at {w} after {ticks}")
  if let some tail := expected then
    unless c.head + tail.length == w.length do throw (IO.userError "wrong row position")
  if preserve || expected.isSome then
    for pos in [:(hi-lo).toNat+1] do
      unless c.tape (lo+pos) == start.tape (lo+pos) do
        throw (IO.userError s!"changed cell on {w}")
  return ticks

private def shortWords : IO Unit := do
  let mut cases := 0
  let mut success := 0
  for n in [:12] do
    for x in [:2^n] do
      let w := code n x
      let expected := GamePrefix.parse w
      let _ ← trial w expected false
      cases := cases+1
      if expected.isSome then success := success+1
  IO.println s!"words={cases} passed={success}"

def main : IO Unit := do
  shortWords
  let mut peak := 0
  let mut ok := 0
  let mut bad := 0
  let mut short := 0
  for q in [1:18] do
    let d := if q ≤ 2 then 1 else if q ≤ 4 then 2 else if q ≤ 8 then 3
      else if q ≤ 16 then 4 else 5
    let front := unary (1+q%3) ++ unary (1+q%5) ++ unary q
    for x in [:2^d] do
      for rest in [[],[true,false,false,true]] do
        let w := front ++ code d x ++ rest
        let expected := if x < q then some rest else none
        let ticks ← trial w expected true
        peak := max ticks peak
        if x < q then ok := ok+1 else bad := bad+1
    for j in [:d] do
      for x in [:2^j] do
        let _ ← trial (front ++ code j x) none false
        short := short+1
  IO.println s!"valid={ok} out_of_range={bad} truncated={short} max_full_ticks={peak}"
  -- Exercise the changes of width on either side of two larger powers.
  for (q,d) in [(31,5),(32,5),(33,6),(63,6),(64,6),(65,7)] do
    let front := unary 1 ++ unary 2 ++ unary q
    for v in [0,q-1,2^d-1].eraseDups do
      let w := front ++ code d v ++ [false,true]
      let ticks ← trial w (if v < q then some [false,true] else none) true
      IO.println s!"q={q} v={v} ticks={ticks}"
    let _ ← trial (front ++ code (d-1) 0) none false
