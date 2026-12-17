import ATL.Complexity.SATCommonDecision

/-! Check rank comparisons on the paired tape, including retained
collisions and opposite pass orders. Exercise both next-test exits. -/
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

private def atom : InputFormula 2 1 := .atom 0
private def team : Vector Bool 2 := #v[true,false]
private def nested : FormulaInput := ⟨2,1,.next team (.next team atom)⟩

example : SATCommonDecision.Fragment 2 nested := by
  refine ⟨by decide,⟨by decide,by decide,by decide,by decide⟩,?_⟩
  unfold nested
  dsimp only
  intro e hit
  rw [closure_preorder] at hit
  have m := List.mem_eraseDups.mp hit
  cases e <;> simp [preorder,expansion,Eventuality.claim,atom] at m

/-- If two positive demands can fire together or two negatives are
unavoidable, separate pair witnesses need not give a common child. -/
private def separates (a b : Vector Bool 2) (positive : Bool) : Bool :=
  let inner := InputFormula.next b atom
  let f := InputFormula.next a inner
  let x : FormulaInput := ⟨2,1,f⟩
  let rs := types f
  let children := rs.filter fun q => q.contains inner != q.contains atom
  let ids := List.finRange (slots f).length
  rs.any fun p =>
    (p.contains f == positive) && (p.contains inner == positive) &&
      (ids.all fun i => ids.all fun j => SATCommonPairs.tested x p children i j) &&
      !survivesNext f p children

#guard separates #v[false,false] #v[false,false] true
#guard separates #v[true,true] #v[true,true] false
#guard separates team #v[false,true] true

private def baseOf (x : FormulaInput) : Array (Symbol SATStamp.size) :=
  (Array.range ((encodeFormula x).length+4)).map fun j : Nat =>
    SATReadRows.output x ((j : Int)-3)

private def cache (s : DecisionLink.Tape SATChildView.width) : Array (Symbol SATChildView.width) :=
  (Array.range 256).map fun j : Nat => s ((j : Int)-128)

private def ranks (label : String) (x : FormulaInput) (expected : Nat) : IO Unit := do
  let cells := baseOf x
  let base : SATCanvas.Base := fun i => if i < -3 then .blank else cells[(i+3).toNat]?.getD .blank
  let b := (encodeFormula x).length
  let es := (SATReadRows.recover base b).filter fun e => SATRankOrder.isNext (SATVirtual.key x e)
  let keys := (slots x.tree).map SATVoteSlots.code
  unless es.length == expected && es.map (SATVirtual.key x) == keys do
    throw (IO.userError "wrong retained order")
  let make := fun bit =>
    let mask := List.replicate (closure x.tree).length bit
    SATCanvas.board base (SATCanvas.paint base (-2) (b+2) mask
      (SATSnapshot.bank [true,false,true] [bit,!bit]))
  let data := cache (SATChildView.pairTape (make false) (make true))
  let s := fun i : Int => data[(i+128).toNat]?.getD .blank
  let mut total := 0
  let mut count := 0
  for e in es do
    let j := keys.idxOf (SATVirtual.key x e)
    for k in [:expected+1] do
      for mode in [true,false] do
        let t ← run (SATRankGuard.machine mode k).2 e.addr s
          (min 2000000 (SATRankGuard.budget b k)) (if mode then k == j else decide (k ≤ j))
          (some e.addr) s
        count := count+1
        total := total+t
  IO.println s!"{label} slots={expected} comparisons={count} ticks={total}"

private def matrix : IO Unit := do
  let x := nested
  let f := x.tree
  let rs := types f
  let ids := List.finRange (slots f).length
  let mut comparisons := 0
  for p in rs do
    for v in SATChoices.masks rs.length do
      let rows := SATChoices.pick rs v
      let ans := ids.all fun i => ids.all fun j => SATCommonPairs.tested x p rows i j
      unless ans == survivesNext f p rows do throw (IO.userError "profile mismatch")
      comparisons := comparisons+1
  IO.println s!"profile comparisons={comparisons}"
  let cells := baseOf x
  let base : SATCanvas.Base := fun i => if i < -3 then .blank else cells[(i+3).toNat]?.getD .blank
  let masks := SATChoices.masks (closure f).length
  for ans in [true,false] do
    let some p := rs.find? (fun p => survivesNext f p [p] == ans)
      | throw (IO.userError "missing singleton")
    let mask := (closure f).map (p.contains ·)
    let v := masks.map (· == mask)
    let d := List.replicate (masks.idxOf mask) false
    let b := (encodeFormula x).length
    let data := cache (SATChildView.clean (SATCanvas.board base
      (SATCanvas.paint base (-2) (b+2) mask (SATSnapshot.bank v d))))
    let s := fun i : Int => data[(i+128).toNat]?.getD .blank
    let t ← run (SATCommonNext.machine 2).2 (-3) s 5000000 ans (some (-3)) s
    IO.println s!"nested answer={ans} ticks={t}"

def main : IO Unit := do
  let c := "11010"
  let a := "0000"
  let g := "10010"
  let n := "01110"
  let parse := fun s => SATInput.parse (bits (c ++ s))
  let some mixed := parse (g ++ n ++ a) | throw (IO.userError "mixed")
  let some collision := parse (n ++ g ++ a) | throw (IO.userError "collision")
  let some repeated := parse ("010" ++ n ++ a ++ n ++ a) | throw (IO.userError "repetition")
  ranks "mixed" mixed 2
  ranks "collision" collision 1
  ranks "repetition" repeated 1
  ranks "nested" nested 2
  matrix
