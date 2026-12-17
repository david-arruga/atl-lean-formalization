import ATL.Complexity.SATProfileSearch

/-! Physical digit traces, cleanup, and exhaustive small signed-profile comparisons. -/
open ATL ATL.Encoding ATL.Complexity

private def bits (s : String) : Word := s.toList.map (· == '1')

private def run {n a : Nat} (m : Machine n a) (start : Int) (input : DecisionLink.Tape a)
    (limit : Nat) (ok : Bool) (finish : Option Int) (expected : DecisionLink.Tape a) : IO Nat := do
  let _ : Inhabited (Symbol a) := ⟨.blank⟩
  let mut q := m.start
  let mut i := start
  let mut t := 0
  let mut cells := (Array.range 256).map fun j : Nat => input ((j : Int)-128)
  while t < limit && (m.answer q).isNone do
    unless -128 ≤ i && i < 128 do throw (IO.userError "outside fixture array")
    let j := (i+128).toNat
    let cmd := m.transition q cells[j]!
    cells := cells.set! j cmd.write
    i := i+cmd.move.offset
    q := cmd.target
    t := t+1
  unless m.answer q == some ok do throw (IO.userError s!"decision after {t} ticks")
  if let some target := finish then
    unless i == target do throw (IO.userError s!"cursor {i}, expected {target}")
    for j in [:256] do
      unless cells[j]! == expected ((j : Int)-128) do
        throw (IO.userError s!"wrong cell {(j : Int)-128}")
  return t

open TypeElimination Voting

private def firstZero : Machine 7 1 where
  start := 0
  answer q := if q.val < 5 then none else some (q == 5)
  transition q z := match q.val with
    | 0 => ⟨1,z,.right⟩
    | 1 => ⟨2,z,.right⟩
    | 2 => ⟨if z == .input true then 4 else 3,z,.left⟩
    | 3 => ⟨5,z,.left⟩
    | _ => ⟨6,z,.left⟩

private def exercise (n m : Nat) : IO Unit := do
  let w := m+m
  let count := (w+1)^n
  let l : SATProfileStrip.Strip := [.input true,.input false]
  let r : SATProfileStrip.Strip := [.input false,.work 0,.input true]
  let frame := fun i => SATProfileStrip.frame l r w (SATProfileStrip.code w n i)
  let mut total := 0
  for idx in List.finRange count do
    let i := idx.val
    let s := frame i
    let d := SATVoteDigits.values (MoveTable.profileOfIndex (n := n) (k := w+1)
      (by omega) idx)
    unless d == SATProfileStrip.code w n i do throw (IO.userError "wrong digits")
    total := total + (← run SATProfileCarry.machine l.length s (2*(n*(w+1))+5)
      (decide (i+1 < count)) (some l.length) (frame ((i+1)%count)))
    total := total + (← run SATProfileReset.machine l.length s (2*(n*(w+1))+5)
      true (some l.length) (frame 0))
    for (v,j) in d.zipIdx do
      let a := SATProfileAddress.addr l w j
      let z := a+1+v
      total := total + (← run (SATProfileRead.scan .right) a s (v+2) true (some z) s)
      total := total + (← run (SATProfileRead.scan .left) z s (v+2) true (some a) s)
  let ctx := Machine.initialTape (a := 0) (bits "101011")
  let start := SATProfileWorkspace.start ctx n w
  let zero := SATProfileWorkspace.atIndex ctx n w 0
  let t ← run (SATProfileWorkspace.build 0) 0 start (SATProfileBuild.cost n w) true (some 0) zero
  let all ← run (SATProfileLoop.run (DecisionSeq.stop (SATProfileWorkspace.width 0) true))
    0 start (SATProfileLoop.clock w n 0) true (some 0) start
  let early ← run (SATProfileLoop.run (SATProfileWorkspace.onDigits 0 firstZero))
    0 start (SATProfileLoop.clock w n 4) (n == 0 || w == 0) (some 0) start
  IO.println s!"players={n} slots={m} profiles={count} ticks={total} build={t} all={all} probe={early}"

private def compareProfiles (label s : String) : IO Unit := do
  let some x := SATInput.parse (bits s) | throw (IO.userError "parse")
  let rs := types x.tree
  let m := (slots x.tree).length
  let ds := (List.range ((m+m+1)^x.players)).map (SATProfileStrip.code (m+m) x.players)
  let mut total := 0
  let mut hits := 0
  for p in rs do
    for mask in SATChoices.masks rs.length do
      let children := SATChoices.pick rs mask
      let direct := ds.all (SATProfileSearch.test x p children)
      unless direct == survivesNext x.tree p children do throw (IO.userError "disagreement")
      total := total+1
      hits := hits+direct.toNat
  IO.println s!"{label} comparisons={total} true={hits}"

def main : IO Unit := do
  for (n,m) in [(0,0),(0,2),(3,0),(1,1),(2,2),(3,2),(2,3)] do
    exercise n m
  let c := "11010"
  let a := "0000"
  compareProfiles "none" (c ++ a)
  compareProfiles "disjoint" (c ++ "01110" ++ "01101" ++ a)
  compareProfiles "extremes" (c ++ "01100" ++ "01111" ++ a)
  compareProfiles "nested" (c ++ "01110" ++ "01110" ++ a)
