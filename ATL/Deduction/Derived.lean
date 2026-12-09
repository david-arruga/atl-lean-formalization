import ATL.Deduction.Calculus

/-! Syntactic derivations of the laws and rules in Proposition 28
of Goranko and van Drimmelen (2006). -/
namespace ATL.Derivable

open Formula
variable {Agent Atom : Type} (p : Atom)

/-- One-step outcome monotonicity follows by applying the rule to a
propositional tautology. -/
theorem next_conj_left (A : Agent → Prop) (φ ψ : Formula Agent Atom) :
    Derivable p (imp (next A (conj φ ψ)) (next A φ)) := by
  apply nextMono
  apply taut
  intro value
  simp only [imp, conj, propEval]
  grind

/-- Derive regularity from disjoint superadditivity, impossibility of forcing
falsity, propositional reasoning, and next-step monotonicity. -/
theorem regular (A : Agent → Prop) (φ : Formula Agent Atom) :
    Derivable p (imp (next A φ) (neg (next (fun a => ¬ A a) (neg φ)))) := by
  let B (a : Agent) := ¬ A a
  let U (a : Agent) := A a ∨ B a
  have combine := superadd (p := p) A B φ (neg φ) (fun _ ha hb => hb ha)
  have reduce : Derivable p (imp (next U (conj φ (neg φ))) (next U (falsity p))) := by
    apply nextMono
    apply taut
    intro value
    simp only [imp, conj, propEval]
    grind
  have propositional : Derivable p
      (imp (imp (conj (next A φ) (next B (neg φ))) (next U (conj φ (neg φ))))
      (imp (imp (next U (conj φ (neg φ))) (next U (falsity p)))
      (imp (neg (next U (falsity p))) (imp (next A φ) (neg (next B (neg φ))))))) := by
    apply taut
    intro value
    simp only [imp, conj, propEval]
    grind
  exact mp (bottom U) (mp reduce (mp combine propositional))

/-- Lift a truth-functional consequence of a theorem to a derivation using
TAUT and modus ponens. Modal subformulas remain propositional variables. -/
theorem of_prop_consequence {φ ψ : Formula Agent Atom} (h : Derivable p φ)
    (entails : ∀ v, propEval v φ → propEval v ψ) : Derivable p ψ := by
  apply mp h (taut _ ?_)
  intro v
  by_cases hv : propEval v φ
  · exact Or.inr (entails v hv)
  · exact Or.inl hv

/-- Combine two theorems using a propositional consequence of both. -/
theorem of_two_prop_consequences {φ ψ χ : Formula Agent Atom} (hφ : Derivable p φ) (hψ : Derivable p ψ)
    (entails : ∀ v, propEval v φ → propEval v ψ → propEval v χ) : Derivable p χ := by
  apply mp hψ (of_prop_consequence p hφ ?_)
  intro v h
  by_cases hv : propEval v ψ
  · exact Or.inr (entails v h hv)
  · exact Or.inl hv

private theorem fromThree {φ ψ χ θ : Formula Agent Atom}
    (hφ : Derivable p φ) (hψ : Derivable p ψ) (hχ : Derivable p χ)
    (entails : ∀ v, propEval v φ → propEval v ψ → propEval v χ → propEval v θ) : Derivable p θ := by
  apply mp hχ (of_two_prop_consequences p hφ hψ ?_)
  intro v hφ' hψ'
  by_cases hv : propEval v χ
  · exact Or.inr (entails v hφ' hψ' hv)
  · exact Or.inl hv

-- Each use closes only a propositional consequence in the TAUT family.
local macro "by_tautology" : tactic => `(tactic|
  (intros; simp only [imp, equiv, conj, truth, propEval] at *; grind))

/-- Proposition 28(3), with the larger coalition given by inclusion. -/
theorem next_coalition_mono {A B : Agent → Prop} (subset : ∀ a, A a → B a)
    (φ : Formula Agent Atom) : Derivable p (imp (next A φ) (next B φ)) := by
  classical
  let D (a : Agent) := B a ∧ ¬ A a
  let U (a : Agent) := A a ∨ D a
  have union_eq : U = B := funext fun a => propext (by
    change (A a ∨ (B a ∧ ¬ A a)) ↔ B a
    specialize subset a
    grind)
  have combine := superadd (p := p) A D φ (truth p) (fun _ ha hd => hd.2 ha)
  have reduce := next_conj_left p U φ (truth p)
  rw [← union_eq]
  exact fromThree p (top D) combine reduce (by unfold U; by_tautology)

/-- Empty-coalition safety includes the present state by the unfolding axiom. -/
theorem everywhere_elim {φ : Formula Agent Atom} (h : Derivable p (everywhere φ)) :
    Derivable p φ :=
  of_two_prop_consequences p h (fpAlways (fun _ => False) φ) (by unfold everywhere; by_tautology)

/-- Proposition 28(7), the derived safety induction rule. -/
theorem always_induction (A : Agent → Prop) {φ θ : Formula Agent Atom}
    (step : Derivable p (imp θ (conj φ (next A θ)))) : Derivable p (imp θ (always A φ)) :=
  everywhere_elim p (mp (necessitate step) (gfp A φ θ))

/-- Proposition 28(8), the derived strong-until induction rule. -/
theorem until_induction (A : Agent → Prop) {φ ψ θ : Formula Agent Atom}
    (step : Derivable p (imp (disj ψ (conj φ (next A θ))) θ)) :
    Derivable p (imp (Formula.until A φ ψ) θ) :=
  everywhere_elim p (mp (necessitate step) (lfp A φ ψ θ))

/-- Proposition 28(4). A theorem relating the operands lifts under always. -/
theorem always_mono (A : Agent → Prop) {φ ψ : Formula Agent Atom} (h : Derivable p (imp φ ψ)) :
    Derivable p (imp (always A φ) (always A ψ)) :=
  always_induction p A (of_two_prop_consequences p h (fpAlways A φ) (by by_tautology))

/-- Proposition 28(5). Both operands of strong until are monotone. -/
theorem until_mono (A : Agent → Prop) {φ φ' ψ ψ' : Formula Agent Atom}
    (guard : Derivable p (imp φ φ')) (target : Derivable p (imp ψ ψ')) :
    Derivable p (imp (Formula.until A φ ψ) (Formula.until A φ' ψ')) :=
  until_induction p A (fromThree p guard target (fpUntil A φ' ψ') (by by_tautology))

/-- Proposition 28(6). Every theorem can be maintained by any coalition. -/
theorem always_necessitate (A : Agent → Prop) {φ : Formula Agent Atom} (h : Derivable p φ) :
    Derivable p (always A φ) := by
  have invariant : Derivable p (imp (truth p) (conj φ (next A (truth p)))) :=
    of_two_prop_consequences p h (top A) (by by_tautology)
  exact of_prop_consequence p (always_induction p A invariant) (by by_tautology)

/-- Exact one-step duality at the grand coalition, in contrast to the
one-sided regularity available for general coalitions. -/
theorem grand_next_duality (φ : Formula Agent Atom) :
    Derivable p (equiv (neg (next (fun _ => False) (neg φ))) (next (fun _ => True) φ)) := by
  have reverse := regular p (fun _ : Agent => True) φ
  have complement : (fun _ : Agent => ¬ True) = (fun _ => False) := by
    funext a
    simp
  rw [complement] at reverse
  exact of_two_prop_consequences p (grand φ) reverse (by by_tautology)

private theorem dual_all (φ : Formula Agent Atom) :
    Derivable p (equiv (neg (next (fun _ => True) φ)) (next (fun _ => False) (neg φ))) :=
  of_prop_consequence p (grand_next_duality p φ) (by by_tautology)

private theorem dual_empty (φ : Formula Agent Atom) :
    Derivable p (equiv (neg (next (fun _ => False) φ)) (next (fun _ => True) (neg φ))) := by
  let E (_ : Agent) := False
  have introNeg : Derivable p (imp φ (neg (neg φ))) := taut _ (by by_tautology)
  have elimNeg : Derivable p (imp (neg (neg φ)) φ) := taut _ (by by_tautology)
  exact fromThree p (grand_next_duality p (neg φ)) (nextMono E introNeg) (nextMono E elimNeg)
    (by unfold E; by_tautology)

/-- If both one-step dualities are derivable, induction for until and safety
lifts them to the duality between eventuality and the negation of safety. -/
private theorem maximality_of_next_duality (A B : Agent → Prop)
    (ab : ∀ χ, Derivable p (equiv (neg (next A χ)) (next B (neg χ))))
    (ba : ∀ χ, Derivable p (equiv (neg (next B χ)) (next A (neg χ))))
    (φ : Formula Agent Atom) :
    Derivable p (equiv (neg (always B (neg φ))) (eventually p A φ)) := by
  let safe := always B (neg φ)
  let hit := eventually p A φ
  have hit_to_unsafe : Derivable p (imp hit (neg safe)) := by
    apply until_induction
    exact of_two_prop_consequences p (fpAlways B (neg φ)) (ba safe) (by unfold safe; by_tautology)
  have miss_to_safe : Derivable p (imp (neg hit) safe) := by
    apply always_induction
    exact of_two_prop_consequences p (fpUntil A (truth p) φ) (ab hit) (by unfold hit eventually; by_tautology)
  exact of_two_prop_consequences p hit_to_unsafe miss_to_safe (by unfold hit safe; by_tautology)

/-- Proposition 28(9), grand-coalition maximality. -/
theorem grand_maximality (φ : Formula Agent Atom) :
    Derivable p (equiv (neg (everywhere (neg φ))) (eventually p (fun _ => True) φ)) :=
  maximality_of_next_duality p _ _ (dual_all p) (dual_empty p) φ

/-- Proposition 28(10), empty-coalition maximality. -/
theorem empty_maximality (φ : Formula Agent Atom) :
    Derivable p (equiv (neg (always (fun _ => True) (neg φ))) (eventually p (fun _ => False) φ)) :=
  maximality_of_next_duality p _ _ (dual_empty p) (dual_all p) φ

end ATL.Derivable
