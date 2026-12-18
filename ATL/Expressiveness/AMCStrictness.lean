import ATL.Expressiveness.AMCTranslation
import ATL.Expressiveness.FiniteRelease

/-! Strictness for AHK02 Theorem 6.1 via the finite strategic release
separation. The witness has two players, two atoms and one ν binder. -/
namespace ATL.AMC
variable {Agent Atom S : Type}

/-- Strategic release with original ATL state operands. -/
def release (A : Agent → Prop) (p q : Formula Agent Atom) : AMC Agent Atom :=
  .nu (.conj q.toAMC (.disj p.toAMC (.dia A (.var 0))))

theorem release_af (A : Agent → Prop) (p q : Formula Agent Atom) :
    (release A p q).AFSentence :=
  ⟨q.toAMC_admissible _, p.toAMC_admissible _, .greatest, rfl⟩

theorem release_eval (M : Model Agent S Atom) (A : Agent → Prop) (p q : Formula Agent Atom)
    (ρ : Env S) (s : S) :
    eval M (release A p q) ρ s ↔ M.release A (M.Satisfies p) (M.Satisfies q) s := by
  rw [release, eval]
  simp only [eval, Formula.toAMC_truth, push]
  constructor
  · rintro ⟨I, hi, inv⟩
    exact M.release_of_postfixed A _ _ I inv s hi
  · exact fun h => ⟨M.release A (M.Satisfies p) (M.Satisfies q), h, fun _ => M.release_postfixed⟩

def witness : AMC (Fin 2) (Fin 2) :=
  release (· = 0) (.atom 1) (.disj (.atom 0) (.atom 1))

theorem witness_af : witness.AFSentence := release_af ..

theorem witness_eval {n : Nat} (G : FiniteCGS 2 n 2) (ρ : Env (Fin n)) (s : Fin n) :
    eval G.toModel witness ρ s ↔ ReleaseFamily.FiniteWins G s :=
  release_eval G.toModel (· = 0) (.atom 1) (.disj (.atom 0) (.atom 1)) ρ s

/-- The two points lie in the same table with exactly 4m+1 states, where
m counts the syntax nodes of the proposed definition. -/
theorem witness_pair (f : Formula (Fin 2) (Fin 2)) :
    let M := (ReleaseFamily.indexed f.nodeCount).toModel
    ∃ s t, (M.Satisfies f s ↔ M.Satisfies f t) ∧
      ∀ ρ, ¬ eval M witness ρ s ∧ eval M witness ρ t := by
  obtain ⟨s, t, same, loses, wins⟩ := ReleaseFamily.finite_separating_pair f
  exact ⟨s, t, same, fun ρ =>
    ⟨fun h => loses ((witness_eval _ ρ s).mp h), (witness_eval _ ρ t).mpr wins⟩⟩

/-- Every proposed ATL definition fails on a finite table, for every
initial valuation of the fixed-point variables. -/
theorem witness_separates (f : Formula (Fin 2) (Fin 2)) :
    ∃ (n : Nat) (G : FiniteCGS 2 n 2) (s : Fin n), ∀ ρ,
      ¬ (G.toModel.Satisfies f s ↔ eval G.toModel witness ρ s) := by
  obtain ⟨s, t, same, separates⟩ := witness_pair f
  by_cases holds : (ReleaseFamily.indexed f.nodeCount).toModel.Satisfies f s
  · exact ⟨_, ReleaseFamily.indexed f.nodeCount, s, fun ρ eq => (separates ρ).1 (eq.mp holds)⟩
  · exact ⟨_, ReleaseFamily.indexed f.nodeCount, t, fun ρ eq =>
      holds (same.mpr (eq.mpr (separates ρ).2))⟩

theorem strictly_more_expressive :
    (∀ f : Formula (Fin 2) (Fin 2), ∃ g : AMC (Fin 2) (Fin 2), g.AFSentence ∧
      ∀ (n : Nat) (G : FiniteCGS 2 n 2) (ρ : Env (Fin n)), eval G.toModel g ρ = G.toModel.Satisfies f) ∧
    (∃ g : AMC (Fin 2) (Fin 2), g.AFSentence ∧
      ∀ f : Formula (Fin 2) (Fin 2), ∃ (n : Nat) (G : FiniteCGS 2 n 2) (s : Fin n),
        ∀ ρ, ¬ (G.toModel.Satisfies f s ↔ eval G.toModel g ρ s)) :=
  ⟨fun f => ⟨f.toAMC, f.toAMC_af, fun _ G => f.toAMC_truth G.toModel⟩,
   witness, witness_af, witness_separates⟩

end ATL.AMC
