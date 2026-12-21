import ATL.Encoding.RelationLimited
import ATL.Encoding.ListedSetBisimulation

namespace ATL.Encoding.Listed.Relation
open RelationCheck
variable {k p : Block.Positive} {q r : Nat}


variable (X : Board k p q) (Y : Board k p r) (mask : Fin k.val → Bool)

def theory (back : Bool) :=
  let M := (source X).target.game.toModel
  let N := (source Y).target.game.toModel
  let F := (· = side mask)
  if back then M.AgreeOn N (Formula.SupportedBy F F) X.start Y.start
  else M.PositiveTheory N F X.start Y.start

theorem solve_theory (x : Valid X) (y : Valid Y) (back : Bool) :
    solve X Y mask back = some true ↔ theory X Y mask back := by
  rw [returns X Y mask back x y]
  cases back
  · exact (decide_simulation _ _ _ _ _ (represents X mask x) (represents Y mask y) _ _).trans
      (Model.positive_iff_simulated _ _ _ (Game.imageFinite_fin _) (Game.imageFinite_fin _) _ _).symm
  · exact (decide_bisimulation _ _ _ _ _ (represents X mask x) (represents Y mask y) _ _).trans
      (Model.supported_iff_bisimilar _ _ _ (Game.imageFinite_fin _) (Game.imageFinite_fin _) _ _).symm

def reduce (Z : Board k p q) : Board k p q :=
  ⟨Z.start,fun s => Sets.clean (Z.rows s)⟩

theorem valid_reduce : Valid (reduce X) ↔ Valid X := Sets.validity (source X)

theorem theory_reduce (x : Valid X) (y : Valid Y) (back : Bool) :
    theory (reduce X) (reduce Y) mask back ↔ theory X Y mask back := by
  have a := fun f => Sets.invariant (source X) x f X.start
  have b := fun f => Sets.invariant (source Y) y f Y.start
  cases back
  · exact ⟨fun h f u s => (b f).mpr (h f u ((a f).mp s)),
      fun h f u s => (b f).mp (h f u ((a f).mpr s))⟩
  · exact ⟨fun h f u => (a f).trans ((h f u).trans (b f).symm),
      fun h f u => (a f).symm.trans ((h f u).trans (b f))⟩

/-- Extensional normalization preserves rejection as well as both
verdicts. No cost invariance is claimed. -/
theorem solve_reduce (back : Bool) :
    solve (reduce X) (reduce Y) mask back = solve X Y mask back := by
  by_cases h : Valid X ∧ Valid Y
  · have x := (valid_reduce X).mpr h.1
    have y := (valid_reduce Y).mpr h.2
    have e := (solve_theory _ _ mask x y back).trans
      ((theory_reduce _ _ mask h.1 h.2 back).trans (solve_theory _ _ mask h.1 h.2 back).symm)
    simp only [solve,(accepted_iff _).mpr x,(accepted_iff _).mpr y,
      (accepted_iff _).mpr h.1,(accepted_iff _).mpr h.2,Bool.and_self,if_true,
      Option.some.injEq] at e ⊢
    exact Bool.eq_iff_iff.mpr e
  · rw [(rejected X Y mask back).mpr h,rejected,valid_reduce,valid_reduce]
    exact h

end ATL.Encoding.Listed.Relation
