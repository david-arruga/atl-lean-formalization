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

open Formula

/-- The derived connective has the usual truth condition. -/
@[simp] theorem satisfies_conj (φ ψ : ATL.Formula Agent Atom) (s : State) :
    M.Satisfies (.conj φ ψ) s ↔ M.Satisfies φ s ∧ M.Satisfies ψ s := by
  classical
  change ¬ (¬ _ ∨ ¬ _) ↔ _
  simp

@[simp] theorem satisfies_imp (φ ψ : ATL.Formula Agent Atom) (s : State) :
    M.Satisfies (imp φ ψ) s ↔ (M.Satisfies φ s → M.Satisfies ψ s) := by
  classical
  change (¬ _ ∨ _) ↔ _
  constructor
  · intro h hp
    exact h.resolve_left (fun hn => hn hp)
  · intro h
    by_cases hp : M.Satisfies φ s
    · exact Or.inr (h hp)
    · exact Or.inl hp

@[simp] theorem satisfies_equiv (φ ψ : ATL.Formula Agent Atom) (s : State) :
    M.Satisfies (equiv φ ψ) s ↔ (M.Satisfies φ s ↔ M.Satisfies ψ s) := by
  simp only [equiv, M.satisfies_conj, M.satisfies_imp, iff_iff_implies_and_implies]

@[simp] theorem satisfies_truth (p : Atom) (s : State) : M.Satisfies (truth p) s :=
  Classical.em _

@[simp] theorem not_satisfies_falsity (p : Atom) (s : State) : ¬ M.Satisfies (falsity p) s :=
  fun h => h (M.satisfies_truth p s)

/-- One strategy reaches the goal on each of its outcomes, possibly at different times. -/
theorem satisfies_eventually_iff (p : Atom) (A : Agent → Prop) (φ : Formula Agent Atom) (s : State) :
    M.Satisfies (eventually p A φ) s ↔ M.Enforces A s (fun path => ∃ i, M.Satisfies φ (path i)) := by
  constructor
  · rintro ⟨F, wins⟩
    refine ⟨F, fun path out => ?_⟩
    obtain ⟨i, hit, _⟩ := wins path out
    exact ⟨i, hit⟩
  · rintro ⟨F, wins⟩
    refine ⟨F, fun path out => ?_⟩
    obtain ⟨i, hit⟩ := wins path out
    exact ⟨i, hit, fun j _ => M.satisfies_truth p (path j)⟩

/-- Enlarging the coalition can only restrict the outcomes of a winning strategy. -/
theorem enforces_coalition_mono {A B : Agent → Prop} (subset : ∀ a, A a → B a)
    {s : State} {objective : (Nat → State) → Prop} (win : M.Enforces A s objective) :
    M.Enforces B s objective := by
  classical
  obtain ⟨F, wins⟩ := win
  let ext : M.Strategy B := fun xs v a _ =>
    if h : A a then F xs v a h else Classical.choice (M.actionNonempty v a)
  refine ⟨ext, fun path out => wins path ⟨out.1, fun i => ?_⟩⟩
  obtain ⟨j, compatible, step⟩ := out.2 i
  exact ⟨j, fun a ha => by simpa [ext, ha] using compatible a (subset a ha), step⟩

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
