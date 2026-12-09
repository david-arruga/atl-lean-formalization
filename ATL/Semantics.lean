import ATL.Formula
import ATL.Game.Next

/-!
Satisfaction over a concurrent game equipped with a valuation. All three
strategic clauses follow Alur, Henzinger and Kupferman (2002), §3.2, p. 686.
Their definitions and the lemmas below apply without a finiteness assumption.
-/
namespace ATL

/-- A concurrent game together with the atomic propositions true in each state. -/
structure Model (Agent State Atom : Type) extends Game Agent State where
  label : State → Atom → Prop

namespace Model

variable {Agent State Atom : Type} (M : Model Agent State Atom)

/-- One coalition strategy enforces the path objective on every compatible play. -/
def Enforces (C : Agent → Prop) (s : State) (objective : (Nat → State) → Prop) : Prop :=
  ∃ F : M.toGame.Strategy C, ∀ path, M.Outcome C s F path → objective path

/-- Truth at a state. In the until clause the witness time can depend on the play. -/
def Satisfies : Formula Agent Atom → State → Prop
  | .atom p, s => M.label s p
  | .neg φ, s => ¬ Satisfies φ s
  | .disj φ ψ, s => Satisfies φ s ∨ Satisfies ψ s
  | .next C φ, s => M.Enforces C s fun path => Satisfies φ (path 1)
  | .always C φ, s => M.Enforces C s fun path => ∀ n, Satisfies φ (path n)
  | .until C φ ψ, s => M.Enforces C s fun path =>
      ∃ n, Satisfies ψ (path n) ∧ ∀ j < n, Satisfies φ (path j)

/-- Formula-level locality of next, including for nested strategic formulas. -/
theorem satisfies_next_iff_cpre (C : Agent → Prop) (φ : Formula Agent Atom) (s : State) :
    M.Satisfies (.next C φ) s ↔ M.cpre C (M.Satisfies φ) s :=
  M.strategic_next_iff_cpre C s (M.Satisfies φ)

/-- An invariant enforced from a state already holds at that state. -/
theorem satisfies_of_always {C : Agent → Prop} {φ : Formula Agent Atom} {s : State}
    (h : M.Satisfies (.always C φ) s) : M.Satisfies φ s := by
  obtain ⟨F, hF⟩ := h
  obtain ⟨path, hp⟩ := M.outcome_nonempty C s F
  simpa only [hp.1] using hF path hp 0

/-- Strong until can be satisfied at time zero with no condition on the left operand. -/
theorem satisfies_until_of_right (C : Agent → Prop) (φ : Formula Agent Atom)
    {ψ : Formula Agent Atom} {s : State} (h : M.Satisfies ψ s) :
    M.Satisfies (.until C φ ψ) s := by
  refine ⟨fun _ v a _ => Classical.choice (M.actionNonempty v a), ?_⟩
  intro path hp
  exact ⟨0, hp.1.symm ▸ h, fun j hj => False.elim (Nat.not_lt_zero j hj)⟩

end Model
end ATL
