import ATL.Game.Always
import ATL.Model.FiniteUntil

/-! State-based strategies for classical ATL. Each strategic modality chooses
its own witness. Its outcome quantifier ranges over all compatible paths. -/
namespace ATL.Model
variable {Agent State Atom : Type} (M : Model Agent State Atom)

/-- A coalition can enforce the path objective using only the current state. -/
def EnforcesPositional (C : Agent → Prop) (s : State) (P : (Nat → State) → Prop) : Prop :=
  ∃ move : M.PositionalStrategy C, ∀ path, M.Outcome C s (fun _ => move) path → P path

theorem enforces_of_positional {C : Agent → Prop} {s : State} {P : (Nat → State) → Prop}
    (h : M.EnforcesPositional C s P) : M.Enforces C s P := by
  obtain ⟨move, win⟩ := h
  exact ⟨fun _ => move, win⟩

/-- State-formula semantics with pure positional quantification at *every*
strategic operator, including operators nested in temporal operands. -/
def SatisfiesPositional : Formula Agent Atom → State → Prop
  | .atom p, s => M.label s p
  | .neg f, s => ¬ SatisfiesPositional f s
  | .disj f g, s => SatisfiesPositional f s ∨ SatisfiesPositional g s
  | .next C f, s => M.EnforcesPositional C s fun path => SatisfiesPositional f (path 1)
  | .always C f, s => M.EnforcesPositional C s fun path => ∀ i, SatisfiesPositional f (path i)
  | .until C f g, s => M.EnforcesPositional C s fun path =>
      ∃ i, SatisfiesPositional g (path i) ∧ ∀ j < i, SatisfiesPositional f (path j)

theorem positional_next_iff (C : Agent → Prop) (P : State → Prop) (s : State) :
    M.EnforcesPositional C s (fun path => P (path 1)) ↔ M.Enforces C s (fun path => P (path 1)) := by
  refine ⟨M.enforces_of_positional, fun win => ?_⟩
  obtain ⟨move, wins⟩ := M.next_positional C P
  exact ⟨move, wins s ((M.strategic_next_iff_cpre C s P).mp win)⟩

theorem positional_always_iff (C : Agent → Prop) (P : State → Prop) (s : State) :
    M.EnforcesPositional C s (fun path => ∀ i, P (path i)) ↔ M.safe C P s := by
  refine ⟨M.enforces_of_positional, fun win => ?_⟩
  obtain ⟨move, wins⟩ := M.invariant_positional C P (M.safe C P) (fun _ => M.safe_postfixed)
  exact ⟨move, wins s win⟩

/-- Once positional witnesses exist for strong until, the already proved X
and G laws give equivalence through arbitrary nesting. -/
theorem satisfiesPositional_eq_of_until
    (untilEquiv : ∀ C (P T : State → Prop) s,
      M.EnforcesPositional C s (fun path => ∃ i, T (path i) ∧ ∀ j < i, P (path j)) ↔
        M.reachUntil C P T s) (f : Formula Agent Atom) :
    M.SatisfiesPositional f = M.Satisfies f := by
  induction f with
  | atom => rfl
  | neg f ih => simp only [SatisfiesPositional, Satisfies, ih]
  | disj f g ih jh => simp only [SatisfiesPositional, Satisfies, ih, jh]
  | next C f ih =>
    funext s
    simp only [SatisfiesPositional, Satisfies, ih]
    exact propext (M.positional_next_iff ..)
  | always C f ih =>
    funext s
    simp only [SatisfiesPositional, Satisfies, ih]
    exact propext (M.positional_always_iff ..)
  | «until» C f g ih jh =>
    funext s
    simp only [SatisfiesPositional, Satisfies, ih, jh]
    exact propext (untilEquiv ..)

variable {q : Nat} (N : Model Agent (Fin q) Atom)

theorem positional_until_iff (C : Agent → Prop) (P T : Fin q → Prop) (s : Fin q) :
    N.EnforcesPositional C s (fun path => ∃ i, T (path i) ∧ ∀ j < i, P (path j)) ↔
      N.reachUntil C P T s := by
  refine ⟨N.enforces_of_positional, fun win => ?_⟩
  obtain ⟨move, wins⟩ := N.untilLayer_positional C P T
  refine ⟨move, fun path out => ?_⟩
  obtain ⟨i, _, hit⟩ := wins q s ((N.reachUntil_iff_layer C P T s).mp win) path out
  exact ⟨i, hit⟩

/-- On finite enumerated states the positional and perfect-recall semantics
have identical truth sets for the entire ATL grammar (AHK, JACM 2002, p. 690). -/
theorem satisfiesPositional_eq (f : Formula Agent Atom) :
    N.SatisfiesPositional f = N.Satisfies f :=
  N.satisfiesPositional_eq_of_until N.positional_until_iff f

end ATL.Model
