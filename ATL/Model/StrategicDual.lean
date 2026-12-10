import ATL.Game.StrategyProfile
import ATL.Game.Release
import ATL.CTL.Embedding

/-! AHK §3.2, p. 686. The same coalition occurs on both sides of path duality. -/
namespace ATL.Formula
variable {Agent Atom : Type}

def dualNext (A : Agent → Prop) (φ : Formula Agent Atom) := neg (next A (neg φ))
def dualAlways (p : Atom) (A : Agent → Prop) (φ : Formula Agent Atom) :=
  neg (eventually p A (neg φ))
def dualEventually (A : Agent → Prop) (φ : Formula Agent Atom) := neg (always A (neg φ))
def dualRelease (A : Agent → Prop) (φ ψ : Formula Agent Atom) :=
  neg (Formula.until A (neg φ) (neg ψ))

end ATL.Formula

namespace ATL.Model
variable {Agent State Atom : Type} (M : Model Agent State Atom)

/-- Every strategy of C admits some compatible play satisfying P. -/
def Unavoidable (C : Agent → Prop) (s : State) (P : (Nat → State) → Prop) :=
  ∀ F : M.Strategy C, ∃ path, M.Outcome C s F path ∧ P path

/-- Each proposed coalition strategy admits an opponent response for P. -/
theorem unavoidable_iff_strategy_responses (A : Agent → Prop) (s : State) (P : (Nat → State) → Prop) :
    M.Unavoidable A s P ↔ ∀ F : M.Strategy A, ∃ H : M.Strategy (fun a => ¬ A a),
      P (M.profilePlay F H s) := by
  constructor
  · intro h F
    obtain ⟨u, out, good⟩ := h F
    obtain ⟨H, rfl⟩ := (M.outcome_iff_exists_profilePlay F s u).mp out
    exact ⟨H, good⟩
  · intro h F
    obtain ⟨H, good⟩ := h F
    exact ⟨_, (M.outcome_iff_exists_profilePlay F s _).mpr ⟨H, rfl⟩, good⟩

/-- One opponent strategy works against every proposal. -/
theorem complement_enforces_iff_uniform_response (A : Agent → Prop) (s : State) (P : (Nat → State) → Prop) :
    M.Enforces (fun a => ¬ A a) s P ↔ ∃ H : M.Strategy (fun a => ¬ A a),
      ∀ F : M.Strategy A, P (M.profilePlay F H s) := by
  constructor
  · rintro ⟨H, wins⟩
    exact ⟨H, fun F => wins _ ((M.complement_outcome_iff_exists_profilePlay H s _).mpr ⟨F, rfl⟩)⟩
  · rintro ⟨H, wins⟩
    refine ⟨H, fun u out => ?_⟩
    obtain ⟨F, rfl⟩ := (M.complement_outcome_iff_exists_profilePlay H s u).mp out
    exact wins F

theorem unavoidable_iff (C : Agent → Prop) (s : State) (P : (Nat → State) → Prop) :
    M.Unavoidable C s P ↔ ¬ M.Enforces C s (fun path => ¬ P path) := by
  classical
  simp [Unavoidable, Enforces]

theorem satisfies_dualNext (C : Agent → Prop) (φ : Formula Agent Atom) (s : State) :
    M.Satisfies (.dualNext C φ) s ↔ M.Unavoidable C s (fun path => M.Satisfies φ (path 1)) :=
  (M.unavoidable_iff ..).symm

theorem satisfies_dualAlways (p : Atom) (C : Agent → Prop) (φ : Formula Agent Atom) (s : State) :
    M.Satisfies (.dualAlways p C φ) s ↔
      M.Unavoidable C s (fun path => ∀ i, M.Satisfies φ (path i)) := by
  classical
  change (¬ M.Satisfies (.eventually p C (.neg φ)) s) ↔ _
  rw [M.satisfies_eventually_iff, M.unavoidable_iff]
  simp [Satisfies]

theorem satisfies_dualEventually (C : Agent → Prop) (φ : Formula Agent Atom) (s : State) :
    M.Satisfies (.dualEventually C φ) s ↔
      M.Unavoidable C s (fun path => ∃ i, M.Satisfies φ (path i)) := by
  rw [M.unavoidable_iff]
  simp [Formula.dualEventually, Satisfies]

theorem satisfies_dualRelease (C : Agent → Prop) (φ ψ : Formula Agent Atom) (s : State) :
    M.Satisfies (.dualRelease C φ ψ) s ↔
      M.Unavoidable C s (Game.ReleaseOn (M.Satisfies φ) (M.Satisfies ψ)) := by
  classical
  have law (path : Nat → State) := Game.not_untilOn_iff_releaseOn
    (fun s => ¬ M.Satisfies φ s) (fun s => ¬ M.Satisfies ψ s) path
  simp only [Classical.not_not] at law
  rw [M.unavoidable_iff]
  unfold Formula.dualRelease
  simp only [Satisfies]
  simp only [← law, Classical.not_not]

/-- AHK's universal path quantifier is the dual of the grand coalition. -/
theorem unavoidable_grand_iff (s : State) (P : (Nat → State) → Prop) :
    M.Unavoidable (fun _ => True) s P ↔ ∀ path, CTL.PathFrom M.Edge s path → P path := by
  classical
  rw [M.unavoidable_iff]
  change (¬ M.Enforces CTL.Quantifier.somePath.coalition s _) ↔ _
  rw [M.enforces_iff_pathQuantifier]
  simp [CTL.Quantifier.holds]

end ATL.Model
