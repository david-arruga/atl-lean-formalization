import ATL.Expressiveness.AMCSemantics
import ATL.Game.Always
import ATL.Game.Until

/-! AHK02 Theorem 6.1, original ATL inclusion. Subtranslations are closed,
so placing one inside a new binder never captures an index. -/
namespace ATL
variable {Agent Atom S : Type}

def Formula.toAMC : Formula Agent Atom → AMC Agent Atom
  | .atom p => .atom p
  | .neg f => f.toAMC.dual
  | .disj f g => .disj f.toAMC g.toAMC
  | .next A f => .dia A f.toAMC
  | .always A f => .nu (.conj f.toAMC (.dia A (.var 0)))
  | .until A f g => .mu (.disj g.toAMC (.conj f.toAMC (.dia A (.var 0))))

theorem Formula.toAMC_admissible (f : Formula Agent Atom) (Γ : Nat → AMC.Kind → Prop) :
    f.toAMC.Admissible Γ := by
  induction f generalizing Γ with
  | atom => trivial
  | neg _ ih => exact (ih (fun _ _ => False)).dual (fun _ _ bad => bad.elim)
  | disj _ _ ih jh => exact ⟨ih Γ, jh Γ⟩
  | next _ _ ih => exact ih Γ
  | always _ _ ih => exact ⟨ih _, .greatest, rfl⟩
  | «until» _ _ _ ih jh => exact ⟨jh _, ih _, .least, rfl⟩

theorem Formula.toAMC_af (f : Formula Agent Atom) : f.toAMC.AFSentence :=
  f.toAMC_admissible _

theorem Formula.toAMC_truth (f : Formula Agent Atom) (M : Model Agent S Atom) (ρ : AMC.Env S) :
    AMC.eval M f.toAMC ρ = M.Satisfies f := by
  induction f generalizing ρ with
  | atom => rfl
  | neg f ih =>
    funext s
    let σ := fun i t => ¬ ρ i t
    have opp : ∀ i t, ρ i t ↔ ¬ σ i t :=
      fun _ _ => ⟨fun h no => no h, Classical.byContradiction⟩
    rw [toAMC, propext (AMC.dual_eval M f.toAMC opp s), ih σ]
    rfl
  | disj _ _ ih jh =>
    funext s
    rw [toAMC, AMC.eval, ih, jh]
    rfl
  | next A f ih =>
    funext s
    rw [toAMC, AMC.eval, ih, M.satisfies_next_iff_cpre]
  | always A f ih =>
    funext s
    rw [toAMC, AMC.eval]
    simp only [AMC.eval, ih, AMC.push]
    apply propext
    constructor
    · rintro ⟨I, hi, inv⟩
      exact M.safe_of_invariant A _ I inv s hi
    · exact fun h => ⟨M.safe A (M.Satisfies f), h, fun _ => M.safe_postfixed⟩
  | «until» A f g ih jh =>
    funext s
    rw [toAMC, AMC.eval]
    simp only [AMC.eval, ih, jh, AMC.push]
    apply propext
    exact ⟨fun h => h (M.reachUntil A (M.Satisfies f) (M.Satisfies g))
      (fun t => (M.reachUntil_unfold _ _ _ t).mpr),
      fun win Y hy => M.reachUntil_induction A _ _ Y hy win⟩

theorem Formula.amc_embedding (f : Formula Agent Atom) :
    f.toAMC.AFSentence ∧ f.toAMC.Scoped 0 ∧
    ∀ (T : Type) (M : Model Agent T Atom) (ρ : AMC.Env T), AMC.eval M f.toAMC ρ = M.Satisfies f :=
  ⟨f.toAMC_af, f.toAMC_af.closed, fun _ => f.toAMC_truth⟩

end ATL
