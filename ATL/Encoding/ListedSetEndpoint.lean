import ATL.Encoding.ListedSetOutput
import ATL.Encoding.ListedPickBudget

namespace ATL.Encoding.Listed.Sets
open Wire Wire.Pull

theorem profile_limit (x : Source) (ok : x.Valid) (s : Fin x.states.val) :
    entries ((normalize x).rows s).menus ≤ 2^cardinalities x :=
  Nat.le_trans (((normalize x).rows s).profiles_le ((validity x).mpr ok s))
    (Nat.pow_le_pow_right (by decide) ((normalize x).local_weight s))

theorem selection (x : Source) (ok : x.Valid)
    (tags : Fin x.states.val → Fin x.players.val → Schedule.Log) :
    Selection.source (normalize x) tags ≤ 2^cardinalities x * (7*cardinalities x)/2 := by
  apply Nat.le_trans (Selection.envelope _ _ _ (profile_limit x ok))
  exact Nat.div_le_div_right (Nat.mul_le_mul_left _
    (Nat.mul_le_mul_left _ ((normalize x).menu_bound ((validity x).mpr ok))))

theorem comparisons (x : Source) (ok : x.Valid)
    (tags : Fin x.states.val → Fin x.players.val → Schedule.Log) :
    StateWork.source (normalize x) tags ≤
      2^cardinalities x * (x.states.val * cardinalities x * (3*indexWidth x.states.val)) :=
  StateWork.weighted_source _ _ _ (profile_limit x ok)

/-- The old wire meter counts parser and compiler events. The separate
selection and digit charges above have their own bounds. -/
theorem wire_events (x : Source) (ok : x.Valid) :
    (Wire.execute (encode (normalize x))).2.total ≤
      2^(4*(size x * (5+indexWidth x.states.val) + labels x + query x)+6) :=
  Nat.le_trans (exponential _) (Nat.pow_le_pow_right (by decide)
    (Nat.add_le_add_right (Nat.mul_le_mul_left 4 (input_bound x ok)) _))

theorem endpoint (x : Source) (ok : x.Valid) :
    ∃ v, (Wire.execute (encode (normalize x))).1 = .emitted v ∧
      decodeGame v = some (normalize x).target ∧
      v.length ≤ size x * (5+indexWidth x.states.val) + labels x + query x +
        x.states.val * 2^cardinalities x * indexWidth x.states.val ∧
      (decideWord (encode (normalize x)) = some true ↔
        x.target.game.toModel.Satisfies x.formula.decode x.start) := by
  let y := normalize x
  have good := (validity x).mpr ok
  obtain ⟨v,hv,hd,hm,hq,_⟩ := end_to_end y (fun s => (y.rows s).target s)
    (fun s => (y.rows s).singleton (good s) s)
  refine ⟨v,hv,hd,?_,?_⟩
  · have e := (emitted_iff (encode y) (encodeGame y.target)).mpr ⟨y,rfl,good,rfl⟩
    rw [erasure,e] at hv
    cases hv
    exact output_bound x ok
  · rw [hq,hm]
    exact (invariant x ok _ _).symm

end ATL.Encoding.Listed.Sets
