import ATL.Complexity.SmallExact
import ATL.Complexity.WideHandoff

/-! First-answer diagnostics. The two machines stop at different
boundaries. Check the original tape including every visited extra cell. -/
open ATL.Complexity ATL.Encoding

private def unary (n : Nat) := List.replicate n true ++ [false]
private def code (d v : Nat) := (List.range d).reverse.map v.testBit
private def bits (s : String) := s.toList.map (· == '1')

private def runTrial {n a : Nat} (m : Machine n a) (limit : Nat) (w : Word)
    (out : Option Word) : IO Nat := do
  let start := m.initial w
  let mut c := start
  let mut ticks := 0
  let mut lo := 0
  let mut hi := 0
  while ticks < limit && (m.answer c.control).isNone do
    c := m.tick c
    ticks := ticks+1
    lo := min lo c.head
    hi := max hi c.head
  unless m.answer c.control == some out.isSome do
    throw (IO.userError s!"answer at {w} after {ticks}")
  if let some tail := out then
    unless c.head + tail.length == w.length && w.drop c.head.toNat == tail do
      throw (IO.userError s!"wrong suffix at {c.head}")
    for pos in [:(hi-lo).toNat+1] do
      unless c.tape (lo+pos) == start.tape (lo+pos) do
        throw (IO.userError s!"changed cell {lo+pos} on {w}")
  return ticks

private def wide (w : Word) (out : Option Word) : IO Nat := do
  unless WidePrefix.parse w == out do throw (IO.userError "reference row")
  runTrial WidePrefix.machine (56*(w.length+5)^4) w out

private def small (w : Word) (out : Option Word) : IO Nat := do
  unless SmallPrefix.parse w == out do throw (IO.userError "reference rows")
  runTrial SmallPrefix.machine (33*(w.length+4)^2) w out

def main : IO Unit := do
  let mut count := 0
  let mut wa := 0
  let mut sa := 0
  for n in [:13] do
    for v in [:2^n] do
      let w := code n v
      let x := WidePrefix.parse w
      let y := SmallPrefix.parse w
      let _ ← wide w x
      let _ ← small w y
      count := count+1
      if x.isSome then wa := wa+1
      if y.isSome then sa := sa+1
  IO.println s!"exhaustive={count} wide={wa} small={sa}"
  let mut trials := 0
  let mut peak := 0
  for (q,d) in [(1,1),(2,1),(3,2),(4,2),(5,3),(8,3),(9,4),(16,4),(17,5)] do
    for menus in [[1],[2,1],[1,2,2]] do
      let front := unary menus.length ++ unary 3 ++ unary q ++ code d (q-1) ++
        [false,false,false] ++ menus.flatMap unary
      let total := menus.foldl (· * ·) 1
      let table := (List.range total).flatMap fun i => code d (i%q)
      for tail in [[],[true,false,false]] do
        let t ← wide (front ++ table ++ tail) (some tail)
        peak := max peak t
        trials := trials+1
      for cut in [0,table.length-1] do
        let _ ← wide (front ++ table.take cut) none
        trials := trials+1
      if q < 2^d then
        let _ ← wide (front ++ table.take (table.length-d) ++ code d q) none
        trials := trials+1
  IO.println s!"widthFixtures={trials} longestSuccess={peak}"
  let query := bits "011100000"
  let second := bits "110101"
  for start in [false,true] do
    let row := bits "11010110" ++ [start] ++ bits "01101110000111"
    let w := row ++ second ++ query
    let a ← wide w (some (second ++ query))
    let b ← small w (some query)
    let _ ← small row none
    let _ ← small (row ++ second) (some [])
    IO.println s!"start={start} rowTicks={a} allRowsTicks={b} truth={modelCheck w}"
  let extra := bits "101011100001000"
  let _ ← wide extra (some [])
  let _ ← small extra none
  -- A product larger than a 64-bit counter on a short actual word.
  let short := unary 65 ++ unary 1 ++ unary 3 ++ [true,false,false] ++
    (List.replicate 65 (unary 2)).flatten ++ [true,false,true]
  let t ← wide short none
  IO.println s!"65 binary menus, {short.length} input bits, rejected in {t} ticks"
