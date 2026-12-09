import ATL.Deduction.Calculus

/-! Syntactic derivations of the first two laws in Proposition 28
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

end ATL.Derivable
