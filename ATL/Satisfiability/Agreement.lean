import ATL.Satisfiability.Decision
import ATL.Satisfiability.EliminationTruth

/-! Agreement on finite satisfiability. The elimination flag has negative
polarity, whereas the certificate procedure returns true for a model.
Neither procedure invokes the other. -/

namespace ATL
variable {k p : Nat}

namespace TypeElimination

/-- Exact signature boundary. The generic elimination semantics permits zero
players, while an AHK table must have at least one player. -/
theorem finiteSatisfiable_iff (f : InputFormula k p) :
    FiniteSatisfiable f.decode ↔ 0 < k ∧ rejects f = false := by
  rw [ScheduledModel.accepts_iff_satisfiable]
  constructor
  · rintro ⟨_, S, s, h⟩
    exact ⟨S.players_pos, _, S.toModel, s, h⟩
  · rintro ⟨players, _, M, _, h⟩
    exact finiteSatisfiable_of_satisfies players f.decode.baseAtom M h

/-- Elimination decides existence of a finite table without a separate base atom. -/
theorem accepts_iff_finiteSatisfiable (players : 0 < k) (f : InputFormula k p) :
    rejects f = false ↔ FiniteSatisfiable f.decode := by
  rw [finiteSatisfiable_iff, and_iff_right players]

/-- Every rejection on a positive signature has an independently checkable
Hilbert refutation, and every such refutation forces rejection. -/
theorem rejects_iff_refutation (players : 0 < k) (base : Fin p) (f : InputFormula k p) :
    rejects f = true ↔ ∃ c : Certificate k p, c.proves base (.neg f) = true := by
  rw [← Certificate.unsatisfiable_iff_refutation players, ← accepts_iff_finiteSatisfiable players]
  cases rejects f <;> decide

/-- The nonempty signature hypothesis cannot be omitted, even for one atom. -/
theorem zero_players_atom (a : Fin p) :
    let f : InputFormula 0 p := .atom a
    rejects f = false ∧ ¬ FiniteSatisfiable f.decode := by
  let M : Model (Fin 0) Unit (Fin p) :=
    { Action := fun _ _ => Unit, actionNonempty := fun _ _ => ⟨()⟩,
      next := fun _ _ => (), label := fun _ _ => True }
  refine ⟨(ScheduledModel.accepts_iff_satisfiable _).mpr ⟨Unit, M, (), True.intro⟩, ?_⟩
  exact fun h => Nat.lt_irrefl 0 ((finiteSatisfiable_iff (.atom a : InputFormula 0 p)).mp h).1

end TypeElimination

namespace Satisfiability
open TypeElimination

/-- Positive certificate answer iff elimination did not reject. -/
theorem check_iff_accepts (players : 0 < k) (base : Fin p) (f : InputFormula k p) :
    check players base f = true ↔ rejects f = false :=
  (check_correct players base f).trans (accepts_iff_finiteSatisfiable players f).symm

/-- Equality of Boolean answers after correcting the polarity. -/
theorem check_eq_not_rejects (players : 0 < k) (base : Fin p) (f : InputFormula k p) :
    check players base f = !rejects f := by
  have h := check_iff_accepts players base f
  cases hc : check players base f <;> cases hr : rejects f <;> simp_all

/-- Changing the base used to search for proofs cannot change the decision. -/
theorem check_base_independent (players : 0 < k) (a b : Fin p) (f : InputFormula k p) :
    check players a f = check players b f := by
  rw [check_eq_not_rejects, check_eq_not_rejects]

end Satisfiability
end ATL
