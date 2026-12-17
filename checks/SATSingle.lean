import ATL.Complexity.SATSingleDecision

/-! Check both exits of the restoring slot visitor against singleton
child semantics. Test binary entry separately on a strategic formula. -/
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

namespace FragmentChecks

def p : InputFormula 1 1 := .atom 0
def allPlayers : Vector Bool 1 := #v[true]
def single : FormulaInput := ⟨1,1,.next allPlayers p⟩
def twice : FormulaInput := ⟨1,1,.disj (.next allPlayers p) (.next allPlayers p)⟩
def impossible : FormulaInput := ⟨1,1,.neg (.next allPlayers (.disj p (.neg p)))⟩
def temporal : FormulaInput := ⟨1,1,.always allPlayers p⟩

#guard single.sat && twice.sat && !impossible.sat

example : SATSingleDecision.Fragment single ∧ SATSingleDecision.Fragment impossible ∧ SATSingleDecision.Fragment twice := by
  refine ⟨⟨by decide,?_⟩,⟨by decide,?_⟩,⟨by decide,?_⟩⟩
  all_goals
    first | unfold single | unfold impossible | unfold twice
    dsimp only
    intro e hit
    rw [closure_preorder] at hit
    have m := List.mem_eraseDups.mp hit
    cases e <;> simp [preorder,expansion,Eventuality.claim,p] at m

example : ¬ SATSingleDecision.Fragment temporal := by
  intro h
  apply h.2 (.escape allPlayers p)
  change InputFormula.neg (.always allPlayers p) ∈ closure (.always allPlayers p)
  rw [closure_preorder]
  apply List.mem_eraseDups.mpr
  simp [preorder,expansion]

end FragmentChecks

private def sample (name s : String) : IO Unit := do
  let some x := SATInput.parse (bits s) | throw (IO.userError s)
  unless (slots x.tree).length == 1 do throw (IO.userError "unexpected slot count")
  let xs := closure x.tree
  let rs := types x.tree
  let cells := (Array.range (s.length+4)).map fun j : Nat => SATReadRows.output x ((j : Int)-3)
  let base : SATCanvas.Base := fun i =>
    if i < -3 then .blank else cells[(i+3).toNat]?.getD .blank
  let make := fun row d =>
    let mask := xs.map fun f => List.contains row f
    SATCanvas.board base (SATCanvas.paint base (-2) (s.length+2) mask
      (SATSnapshot.bank [true,false,true] d))
  let mut total := 0
  for ans in [true,false] do
    let some (p,q) := (rs.flatMap fun p => rs.map (p,·)).find?
        (fun (p,q) => survivesNext x.tree p [q] == ans)
      | throw (IO.userError s!"missing {name} case")
    let tape := SATChildView.pairTape (make p [false]) (make q [true,true])
    let data := (Array.range 256).map fun j : Nat => tape ((j : Int)-128)
    let cached := fun i : Int => data[(i+128).toNat]?.getD .blank
    let t ← run (SATSlotMatch.machine SATSingleNext.programs).2 (-3) cached
      (min 2000000 (SATSlotMatch.budget s.length 0)) ans (some (-3)) cached
    total := total+t
  IO.println s!"{name} exits=2 ticks={total}"

/-- For G_empty X_all p each pass has one slot. Supply its guard
bits from the reference profile and run the physical matching code. -/
private def mixed : IO Unit := do
  let some x := SATInput.parse (bits "1010100001110000") | throw (IO.userError "mixed")
  let f := x.tree
  let m := (slots f).length
  unless m == 2 do throw (IO.userError "two slots expected")
  if hm : 0 < m then
    let rs := types f
    let xs := closure f
    let b := (encodeFormula x).length
    let cells := (Array.range (b+4)).map fun j : Nat => SATReadRows.output x ((j : Int)-3)
    let base : SATCanvas.Base := fun i =>
      if i < -3 then .blank else cells[(i+3).toNat]?.getD .blank
    let make := fun row =>
      let mask := xs.map fun a => List.contains row a
      SATCanvas.board base (SATCanvas.paint base (-2) (b+2) mask SATLayout.clear)
    let ids := List.finRange m
    let gen := fun j : Fin m => (slots f)[j.val].2 == f
    let some jg := ids.find? gen | throw (IO.userError "no generated slot")
    let some jx := ids.find? (!gen ·) | throw (IO.userError "no explicit slot")
    let mut total := 0
    let mut count := 0
    for i in List.finRange ((m+m+1)^x.players) do
      let j := MoveTable.profileOfIndex (k := m+m+1) (by omega) i
      let v := signedVotes (ownerOf f) hm j
      let programs : SATSlotNode.Programs := fun g sign =>
        let k := if g then jg else jx
        let hit := if sign then
          decide (∀ a : Fin x.players, (ownerOf f k)[a.val] = true → v a = .inl k)
          else decide (negativeMatch (ownerOf f) v k)
        ⟨_,DecisionSeq.stop SATChildView.width hit⟩
      for ans in [true,false] do
        let some (p,q) := (rs.flatMap fun p => rs.map (p,·)).find?
            (fun (p,q) => decide (Matches f p q v) == ans)
          | throw (IO.userError "missing mixed case")
        let tape := SATChildView.pairTape (make p) (make q)
        let data := (Array.range 256).map fun k : Nat => tape ((k : Int)-128)
        let cached := fun k : Int => data[(k+128).toNat]?.getD .blank
        let t ← run (SATSlotMatch.machine programs).2 (-3) cached
          (min 2000000 (SATSlotMatch.budget b 0)) ans (some (-3)) cached
        total := total+t
        count := count+1
    IO.println s!"mixed visits={count} ticks={total}"
  else throw (IO.userError "no slots")

def main : IO Unit := do
  mixed
  let a := "0000"
  let h := "1010"
  let w := bits (h ++ "0111" ++ a)
  let some x := SATInput.parse w | throw (IO.userError "binary")
  let rs := survivors x.tree
  let flags := (SATLive.candidates x).map fun r => rs.contains r
  let out := SATPairLayout.outer (SATCanvas.board (SATReadRows.output x)
    (SATTypeBits.bits (SATRootSlot.result x flags)))
  unless x.sat do throw (IO.userError "reference answer")
  let t ← run SATSingleDecision.machine 0 (Machine.initialTape w) 5000000 true (some (-3))
    (SATPairLayout.image SATPairInput.wire out)
  IO.println s!"binary X answer=true ticks={t}"
  sample "X-neg" ("11010" ++ "01110" ++ "001" ++ a)
  sample "G" (h ++ "1001" ++ a)
  sample "U" (h ++ "1010" ++ a ++ a)
