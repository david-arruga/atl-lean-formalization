import ATL.Game.TurnBased
import ATL.Model.FiniteCGS

namespace ATL.FiniteCGS

/-- AHK §2.1.1 expressed literally in the enumerated action table. -/
theorem turnBased_iff_moveCount {k q p : Nat} (S : FiniteCGS k q p) :
    S.toModel.TurnBased ↔ ∀ s, ∃ owner, ∀ b, b ≠ owner → S.moveCount s b = 1 := by
  constructor
  · intro turns s
    obtain ⟨owner, other⟩ := turns s
    refine ⟨owner, fun b different => ?_⟩
    have pos := S.moves_pos s b
    apply Classical.byContradiction
    intro ne
    have eq := (other b different).allEq (⟨0,pos⟩ : Fin (S.moveCount s b)) ⟨1,by omega⟩
    exact Nat.zero_ne_one (congrArg Fin.val eq)
  · intro counts s
    obtain ⟨owner, other⟩ := counts s
    refine ⟨owner, fun b different => ?_⟩
    change Subsingleton (Fin (S.moveCount s b))
    rw [other b different]
    infer_instance

end ATL.FiniteCGS
