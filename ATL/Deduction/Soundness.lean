import ATL.Deduction.Calculus
import ATL.Game.Coalition
import ATL.Game.Reachability
import ATL.Model.FiniteUntil

/-! Soundness on concurrent games for the calculus in Definition 27
of Goranko and van Drimmelen (2006). -/
namespace ATL.Model

variable {Agent State Atom : Type} (M : ATL.Model Agent State Atom)
open ATL.Formula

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

/-- Interpreting each propositional variable by its truth at s recovers ATL truth. -/
theorem propEval_satisfies (φ : ATL.Formula Agent Atom) (s : State) :
    propEval (fun χ => M.Satisfies χ s) φ ↔ M.Satisfies φ s := by
  induction φ with
  | neg φ ih => exact not_congr ih
  | disj φ ψ ihφ ihψ => exact or_congr ihφ ihψ
  | atom | next | always | «until» => rfl

end ATL.Model

namespace ATL

/-- Validity for this signature over all finite AHK tables and all their states. -/
def FiniteValid {k p : Nat} (φ : Formula (Fin k) (Fin p)) : Prop :=
  ∀ {q : Nat} (S : FiniteCGS k q p) (s : Fin q), S.toModel.Satisfies φ s

/-- Every derivation in the premise-free calculus is sound for the
strategy semantics, with no bound on states or legal moves. -/
theorem Derivable.sound_model {Agent State Atom : Type} {base : Atom} {φ : Formula Agent Atom}
    (proof : Derivable base φ) (M : Model Agent State Atom) : ∀ s, M.Satisfies φ s := by
  induction proof with
  | taut φ truth =>
    exact fun s => (M.propEval_satisfies φ s).mp (truth _)
  | bottom A =>
    intro s h
    obtain ⟨m, hm⟩ := (M.satisfies_next_iff_cpre ..).mp h
    obtain ⟨j, hj⟩ := M.exists_completion A s m
    exact hm j hj (M.satisfies_truth base _)
  | top A =>
    intro s
    apply (M.satisfies_next_iff_cpre ..).mpr
    exact M.cpre_mono A (fun t _ => M.satisfies_truth base t) (M.cpre_true A s)
  | grand φ =>
    intro s
    apply (M.satisfies_imp ..).mpr
    intro h
    apply (M.satisfies_next_iff_cpre ..).mpr
    apply (M.cpre_all_iff_not_empty_compl ..).mpr
    exact fun contra => h ((M.satisfies_next_iff_cpre ..).mpr contra)
  | superadd A B φ ψ hd =>
    intro s
    apply (M.satisfies_imp ..).mpr
    intro hab
    obtain ⟨ha, hb⟩ := (M.satisfies_conj ..).mp hab
    exact M.satisfies_next_superadditive hd ha hb
  | fpAlways A φ =>
    intro s
    apply (M.satisfies_equiv ..).mpr
    rw [M.satisfies_conj, M.satisfies_next_iff_cpre]
    exact (M.satisfies_always_greatest A φ).1 s
  | gfp A φ θ =>
    intro s
    apply (M.satisfies_imp ..).mpr
    simp only [Formula.everywhere, M.satisfies_empty_always_iff_reachable, M.satisfies_imp,
      M.satisfies_conj, M.satisfies_next_iff_cpre]
    exact M.safe_of_reachable_invariant s A (M.Satisfies φ) (M.Satisfies θ)
  | fpUntil A φ ψ =>
    intro s
    apply (M.satisfies_equiv ..).mpr
    change _ ↔ M.Satisfies ψ s ∨ M.Satisfies (.conj φ (.next A (.until A φ ψ))) s
    rw [M.satisfies_conj, M.satisfies_next_iff_cpre]
    exact M.reachUntil_unfold A (M.Satisfies φ) (M.Satisfies ψ) s
  | lfp A φ ψ θ =>
    intro s
    apply (M.satisfies_imp ..).mpr
    simp only [Formula.everywhere, M.satisfies_empty_always_iff_reachable, M.satisfies_imp]
    intro premise
    apply M.reachUntil_induction_reachable s A (M.Satisfies φ) (M.Satisfies ψ) (M.Satisfies θ)
    intro t ht step
    apply premise t ht
    change M.Satisfies ψ t ∨ M.Satisfies (.conj φ (.next A θ)) t
    rw [M.satisfies_conj, M.satisfies_next_iff_cpre]
    exact step
  | mp _ _ hφ himp => exact fun s => (M.satisfies_imp ..).mp (himp s) (hφ s)
  | nextMono A _ ih =>
    intro s
    apply (M.satisfies_imp ..).mpr
    rw [M.satisfies_next_iff_cpre, M.satisfies_next_iff_cpre]
    exact M.cpre_mono A (fun t => (M.satisfies_imp ..).mp (ih t))
  | necessitate _ ih =>
    exact fun s => (M.satisfies_empty_always_iff_reachable _ s).mpr (fun t _ => ih t)

/-- Specialization to finite AHK transition tables. -/
theorem Derivable.sound {k p : Nat} {base : Fin p} {φ : Formula (Fin k) (Fin p)}
    (proof : Derivable base φ) : FiniteValid φ :=
  fun S s => proof.sound_model S.toModel s

end ATL
