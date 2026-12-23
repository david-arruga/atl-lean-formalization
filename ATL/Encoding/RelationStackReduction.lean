import ATL.Encoding.RelationStackTapeLower

/-! A single log-space map works at all positive caps. Even negative
instances are mapped to legal one-player games. Both machines finish
validation and decide the semantic question on the same pair. -/
namespace ATL.Encoding.Listed.Relation.StackSweep
open ATL.Complexity VM Forward RelationCheck Validation

theorem legal_verdict (K : Nat) (back : Bool) (z : Instance)
    (cap : z.left.players.val ≤ K) (ok : legal z) :
    let w := pair.bits z
    (limited K w back).1 = some (VM.decision z back) ∧
      (comparisonMachine K back).observe w (deadline K w.length) = some (VM.decision z back) ∧
      (VM.decision z back = true ↔ Related z back ok) := by
  have e := VM.semantic z back ok
  have g : (limited K (pair.bits z) back).1 = some (VM.decision z back) :=
    (limited_iff ..).mpr ⟨z,rfl,cap,ok,e⟩
  exact ⟨g,by rw [tape_observe,g]; rfl,e⟩

theorem common_reduction {L : Language} (h : InP L) :
    ∃ f, LogSpaceMap f ∧ ∀ w : Word, ∃ (z : Instance) (ok : legal z) (b : Bool),
      f w = pair.bits z ∧ z.left.players.val = 1 ∧ z.mask.toList = [true] ∧
      (b = true ↔ L w) ∧
      ∀ (K : Nat), 0 < K → ∀ back : Bool,
        permitted K (f w) = some z ∧
        (b = true ↔ Related z back ok) ∧
        (limited K (f w) back).1 = some b ∧
        (comparisonMachine K back).observe (f w) (deadline K (f w).length) = some b := by
  obtain ⟨k,n,a,M,dec⟩ := h
  let f := ChoiceGraph.reductionWord M k
  refine ⟨f,ChoiceGraph.SecondTable.logSpace M k,?_⟩
  intro w
  obtain ⟨p,q,r,X,Y,eq,_⟩ := ChoiceGraph.reduction_presents M k w
  let z := Serial.instanceOf X Y
  have ok : legal z := Serial.legal_pair X Y
  have law (back : Bool) : VM.decision z back = true ↔ L w := by
    have g := ChoiceGraph.reduction_iff M dec 1 (by decide) back w
    unfold ChoiceGraph.language at g
    rw [eq,(legal_verdict 1 back z (Nat.le_refl _) ok).1,Option.some.injEq] at g
    exact g
  refine ⟨z,ok,VM.decision z false,eq,rfl,rfl,law false,?_⟩
  intro K pos back
  have cap : z.left.players.val ≤ K := pos
  have bit : VM.decision z back = VM.decision z false :=
    Bool.eq_iff_iff.mpr ((law back).trans (law false).symm)
  obtain ⟨a,b,c⟩ := legal_verdict K back z cap ok
  change f w = pair.bits z at eq
  rw [eq,← bit]
  exact ⟨(permitted_iff ..).mpr ⟨rfl,cap,ok⟩,c,a,b⟩

end ATL.Encoding.Listed.Relation.StackSweep
