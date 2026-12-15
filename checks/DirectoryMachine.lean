import ATL.Complexity.TableHandoff
import ATL.Complexity.GuardedTable

/-! Run actual decision-machine ticks, stopping at the first flagged
control. Use explicit headers and products as independent fixtures. -/
open ATL.Complexity ATL.Encoding

private def unary (n : Nat) := List.replicate n true ++ [false]
private def code (d v : Nat) := (List.range d).reverse.map v.testBit

private def trial (w : Word) (expected : Option Word) (preserve : Bool) : IO Nat := do
  let m := DirectoryPrefix.machine
  let start := m.initial w
  let mut c := start
  let mut ticks := 0
  let mut lo := 0
  let mut hi := 0
  for _ in [:24*(w.length+2)^2] do
    if (m.answer c.control).isSome then break
    c := m.tick c
    ticks := ticks+1
    lo := min lo c.head
    hi := max hi c.head
  unless m.answer c.control == some expected.isSome && DirectoryPrefix.parse w == expected do
    throw (IO.userError s!"answer at {w} after {ticks}")
  if let some tail := expected then
    unless c.head + tail.length == w.length do throw (IO.userError "wrong table position")
  if preserve || expected.isSome then
    for pos in [:(hi-lo).toNat+1] do
      unless c.tape (lo+pos) == start.tape (lo+pos) do
        throw (IO.userError s!"changed cell on {w}")
  return ticks

private def guarded (two : Bool) (sizes : List Nat) (w : Word) : IO Nat := do
  let m := GuardedTable.machine two
  let d := sizes.flatMap unary
  let n := sizes.foldl (· * ·) 1
  let ok := n ≤ w.length && (two || !(w.take n).contains true)
  let data := [Symbol.input true, MenuCarry.guardCell] ++ TapeView.raw 3 d ++
    MenuCarry.stopCell :: WidthReturn.suffixCells w
  let start := TapeView.tape data
  let mut c := { control := m.start, head := (d.length : Int)+2, tape := start : Config _ _ }
  let mut ticks := 0
  for _ in [:4*(w.length+d.length+2)^2] do
    if (m.answer c.control).isSome then break
    c := m.tick c
    ticks := ticks+1
  unless m.answer c.control == some ok do throw (IO.userError s!"guarded {sizes} {w}")
  if ok then
    unless c.head == (d.length : Int)+3+n do throw (IO.userError "wrong suffix")
    for pos in [:data.length+1] do
      unless c.tape pos == start pos do throw (IO.userError "table restoration")
  return ticks

def main : IO Unit := do
  let mut cases := 0
  let mut yes := 0
  for n in [:13] do
    for v in [:2^n] do
      let w := code n v
      let expected := DirectoryPrefix.parse w
      let _ ← trial w expected false
      cases := cases+1
      if expected.isSome then yes := yes+1
  IO.println s!"exhaustive={cases} passed={yes}"
  let mut dirs := 0
  let mut peak := 0
  for sizes in [[1],[3,1],[1,2,1],[2,3,2],[4,2,1,3]] do
    for p in [1,2,5] do
      for (q,bits,start) in [(1,1,0),(2,1,1),(3,2,2),(5,3,3),(8,3,7),(9,4,8)] do
        let header := unary sizes.length ++ unary p ++ unary q ++ code bits start
        let fields := code p 21 ++ sizes.flatMap unary
        for n in [:fields.length] do
          let _ ← trial (header ++ fields.take n) none false
          dirs := dirs+1
        for tail in [[],[true],[false,true,false]] do
          let ticks ← trial (header ++ fields ++ tail) (some tail) true
          peak := max ticks peak
          dirs := dirs+1
        let _ ← trial (header ++ code p 21 ++ (sizes.dropLast.flatMap unary) ++ [false,true]) none false
        dirs := dirs+1
  IO.println s!"directory={dirs} maxSuccessful={peak}"
  let large := unary 65 ++ unary 1 ++ unary 1 ++ [false,true] ++
    (List.replicate 65 (unary 2)).flatten
  let t ← trial large (some []) true
  IO.println s!"65 binary menus without payload, directory ticks={t}"
  let mut runs := 0
  let mut high := 0
  for sizes in [[],[1],[2],[1,1,1],[2,3],[3,1,2],[2,2,2],[2,3,2]] do
    let n := sizes.foldl (· * ·) 1
    for two in [false,true] do
      for len in [:n+3] do
        for w in [List.replicate len false,List.replicate len true,code len 1,code len 170] do
          let ticks ← guarded two sizes w
          high := max high ticks
          runs := runs+1
  IO.println s!"guarded={runs} maxTicks={high}"
  let t' ← guarded true (List.replicate 65 2) [true,false,true]
  IO.println s!"truncated 65-factor table ticks={t'}"
  -- Same directory for opposite answers. Frame the payload independently.
  let bits := fun (s : String) => s.toList.map (· == '1')
  for (start,query,truth) in [("0","011100000",true),("0","011010000",false),
      ("1","011010000",true)] do
    let tail := bits ("000111110101" ++ query)
    let w := bits ("11010110" ++ start ++ "01101110") ++ tail
    unless w.length == 38 && modelCheck w == truth do throw (IO.userError "fixture semantics")
    let a ← trial w (some tail) true
    let b ← guarded true [2,3] tail
    IO.println s!"start={start} query={query} truth={truth} directory={a} guarded={b}"
