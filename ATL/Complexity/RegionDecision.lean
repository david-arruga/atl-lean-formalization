import ATL.Complexity.RegionDriver

/-! IndexedDecision on the enlarged alphabet. Charge conversion from
the raw input once, including on malformed words. -/
namespace ATL.Complexity.RegionDecision
open Encoding Instructions DecisionLink DecisionSeq RegionDriver RowOffsets
open IndexedDecision (Policy answer supported budget cost)

variable {n : Nat} (M : Machine n RegionBuffer.width)

abbrev readout := RegionLift.lift IndexedDecision.readout
abbrev core := follow (RegionLift.lift DualIndex.machine) (follow (driver M) readout)
abbrev validate := RegionLift.lift (AlphabetLift.extend 36 WordValidator.machine)
abbrev machine := follow RegionBoot.machine (follow validate (core M))

variable {M} {P : Policy} {B : Nat → Nat}

theorem canonical (x : GameInput) {b : Nat} (body : Local M x (P x) b) :
    let w := encodeGame x
    ∃ t ≤ budget w.length b, ∃ i v,
      Call (core M) 0 (RegionLift.wrap (Machine.initialTape w)) t (answer P w) i v := by
  obtain ⟨t,a,y⟩ := DualIndex.call x
  have h := RegionLift.call y
  obtain ⟨u,c,i,s,g,post⟩ := RegionDriver.compiled body
  have cap := (GameBounds.decoded (x := x) (w := encodeGame x) (by simp)).nodes
  have := Nat.mul_le_mul_right b (show x.formula.decode.nodeCount ≤ (encodeGame x).length by omega)
  change Call _ _ _ _ (supported P x) _ _ at g
  cases e : supported P x with
  | false =>
    rw [e] at g
    refine ⟨t+u,by unfold budget; omega,i,s,?_⟩
    rw [IndexedDecision.answer,show decodeGame (encodeGame x) = some x by simp]
    simp only [e,Bool.false_and]
    exact pass h (fail readout g)
  | true =>
    obtain ⟨rfl,rfl⟩ := post e
    rw [e] at g
    obtain ⟨v,d,j,z,f⟩ := RegionAnswer.readout x (RegionEval.eval x x.formula)
    rw [RegionEval.same] at f
    refine ⟨t+(u+v),by unfold budget; omega,j,RegionLift.wrap (RowTrack.tape (marks x) z),?_⟩
    rw [IndexedDecision.answer,show decodeGame (encodeGame x) = some x by simp]
    simp only [e,Bool.true_and]
    exact pass h (pass g (RegionLift.call (RowTrack.call (marks x) f)))

theorem total (ops : ∀ x, Local M x (P x) (B (encodeGame x).length)) (w : Word) :
    ∃ t ≤ 2*w.length+2+cost w.length (B w.length), (machine M).FirstHalt w t (answer P w) := by
  obtain ⟨t,le,i,v,f,post⟩ := WordValidator.call w
  have z := AlphabetLift.call 36 f
  rw [AlphabetLift.initial] at z
  have y := RegionLift.call z
  have a := RegionBoot.call w
  cases e : GameScan.valid w with
  | false =>
    rw [e] at y
    have no : decodeGame w = none := by
      cases h : decodeGame w with
      | none => rfl
      | some x =>
        have := (GameScan.valid_iff w).mpr ⟨x,(decodeGame_iff ..).mp h⟩
        exact False.elim (Bool.false_ne_true (e.symm.trans this))
    rw [IndexedDecision.answer,no]
    exact ⟨_,Nat.add_le_add (Nat.le_refl _) (Nat.le_trans le (Nat.le_add_right ..)),
      (initial (pass a (fail (core M) y))).1⟩
  | true =>
    obtain ⟨rfl,rfl⟩ := post e
    rw [e,AlphabetLift.initial] at y
    obtain ⟨x,rfl⟩ := (GameScan.valid_iff w).mp e
    obtain ⟨u,l,j,s,g⟩ := canonical (P := P) x (ops x)
    exact ⟨_,Nat.add_le_add (Nat.le_refl _) (Nat.add_le_add le l),(initial (pass a (pass y g))).1⟩

end ATL.Complexity.RegionDecision
