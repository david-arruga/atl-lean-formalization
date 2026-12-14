import ATL.Encoding.FormulaInput
import ATL.Complexity.WorkSpace
import ATL.Complexity.ClaimTable

/-! The precise writer obligation for the fixed-query hardness reduction. -/
namespace ATL.Complexity.ClaimGame
open Encoding

/-- Only well-formed turn-based instances of the fixed formula qualify. -/
def FixedLanguage (v : Word) : Prop :=
  ∃ x : GameInput, v = encodeGame x ∧ x.game.toModel.TurnBased ∧
    FormulaInput.mk x.players.val x.atoms.val x.formula =
      ⟨2,1,InputFormula.encode query queryDecisions⟩ ∧ modelCheck v = true

theorem fixed_iff {n a : Nat} (D : Machine n a) (k : Nat) (w : Word) :
    FixedLanguage (encodeGame (instanceAt D k w)) ↔
      modelCheck (encodeGame (instanceAt D k w)) = true := by
  constructor
  · rintro ⟨_,_,_,_,h⟩
    exact h
  · intro h
    refine ⟨_,rfl,?_,rfl,h⟩
    unfold instanceAt
    rw [input_game]
    exact numbered_turnBased _ _

/-- A sufficient condition for MC-007. Producing the encoded words with
the stated work-space bound remains a separate construction. -/
theorem hard_of_writer
    (writer : ∀ {n a : Nat} (D : Machine n a) (k : Nat),
      LogSpaceMap (fun w => encodeGame (instanceAt D k w))) :
    PHard FixedLanguage ∧ PHard (fun w => modelCheck w = true) := by
  constructor
  · intro L h
    obtain ⟨k,n,a,D,correct⟩ := word_reduction h
    refine ⟨_,writer D k,fun w => ?_⟩
    rw [fixed_iff]
    exact (correct w).2.2
  · intro L h
    obtain ⟨k,n,a,D,correct⟩ := word_reduction h
    exact ⟨_,writer D k,fun w => (correct w).2.2⟩

end ATL.Complexity.ClaimGame
