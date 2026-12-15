import ATL

/-! Inspect the range of the reduction on both positive and negative inputs.
The same function supplies valid instances, polynomial output length and the
two truth equivalences. -/
open ATL ATL.Complexity ATL.Encoding ClaimGame

theorem fixedRange (L : Language) (h : InP L) :
    ∃ (x : Word → GameInput) (e : Nat),
      LogSpaceMap (fun w => encodeGame (x w)) ∧
      ∀ w, (encodeGame (x w)).length < (w.length+2)^e ∧
        (x w).game.toModel.TurnBased ∧
        FormulaInput.mk (x w).players.val (x w).atoms.val (x w).formula =
          ⟨2,1,InputFormula.encode query queryDecisions⟩ ∧
        (FixedLanguage (encodeGame (x w)) ↔ L w) ∧
        (modelCheck (encodeGame (x w)) = true ↔ L w) := by
  obtain ⟨k,n,a,D,correct⟩ := word_reduction h
  have writer := ChallengeBlock.writer D k
  obtain ⟨e,size⟩ := writer.poly_length
  refine ⟨instanceAt D k,e,writer,fun w => ?_⟩
  have truth := (correct w).2.2
  exact ⟨size w,(correct w).1,rfl,(fixed_iff D k w).trans truth,truth⟩

#print axioms fixedRange
