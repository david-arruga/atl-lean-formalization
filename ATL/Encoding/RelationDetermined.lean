import ATL.Encoding.RelationSigned
import ATL.Model.DeterminedSimulation

namespace ATL.Encoding.Listed.Relation
open RelationCheck
variable {k p : Block.Positive} {q r : Nat}


variable (X : Board k p q) (Y : Board k p r) (m : Fin k.val → Bool)

/-- On a determined source the second mask cannot remove any more
pairs at stabilization. No turn assumption is imposed on the target. -/
theorem determined_result (x : Valid X) (y : Valid Y)
    (det : ∀ s, ((source X).system x).toModel.DeterminedAt (side m) s) :
    mixed X Y m (fun i => !(m i)) = solve X Y m false := by
  have e := (complement X Y m x y).trans
    (Model.determined_iff _ ((source Y).system y).toModel _ det
      (Game.imageFinite_fin _) (Game.imageFinite_fin _) X.start Y.start)
  have f := (returns X Y m false x y true).trans
    (decide_simulation _ _ _ _ _ (represents X m x) (represents Y m y) X.start Y.start)
  have same := e.trans f.symm
  simp only [mixed,solve,(accepted_iff _).mpr x,(accepted_iff _).mpr y,
    Bool.and_self,if_true,Option.some.injEq] at same ⊢
  exact Bool.eq_iff_iff.mpr same

theorem turn_based (x : Valid X) (y : Valid Y)
    (turns : ((source X).system x).toModel.TurnBased) :
    mixed X Y m (fun i => !(m i)) = solve X Y m false := by
  apply determined_result X Y m x y
  intro s
  obtain ⟨_,ctrl⟩ := turns.exists_controller s
  exact Game.determined_of_controller ctrl _

end ATL.Encoding.Listed.Relation
