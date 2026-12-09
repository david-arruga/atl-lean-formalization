import ATL.Deduction.Derived
import ATL.Deduction.Soundness

/-!
Consistency and the first local construction for completeness, following
Goranko and van Drimmelen (2006), §4.3, Lemma 31. Finite families are lists
and their conjunction folds from the right with truth as the empty case.
-/
namespace ATL

open Formula

/-- Syntactic consistency of one formula in the premise-free calculus. -/
def Consistent {Agent Atom : Type} (p : Atom) (φ : Formula Agent Atom) : Prop :=
  ¬ Derivable p (neg φ)

/-- A state in some finite AHK model of the given signature satisfies φ. -/
def FiniteSatisfiable {k p : Nat} (φ : Formula (Fin k) (Fin p)) : Prop :=
  ∃ q, ∃ S : FiniteCGS k q p, ∃ s, S.toModel.Satisfies φ s

theorem FiniteSatisfiable.consistent {k p : Nat} {φ : Formula (Fin k) (Fin p)}
    (h : FiniteSatisfiable φ) (base : Fin p) : Consistent base φ := by
  obtain ⟨_, S, s, hs⟩ := h
  exact fun refutes => refutes.sound S s hs

/-- Reduction of finite completeness to finite model existence for consistent
formulas, for a nonempty player signature. Both sides are statements to prove. -/
theorem finiteCompleteness_iff_modelExistence {k p : Nat} (base : Fin p) :
    (∀ φ : Formula (Fin (k + 1)) (Fin p), FiniteValid φ → Derivable base φ) ↔
    (∀ φ : Formula (Fin (k + 1)) (Fin p), Consistent base φ → FiniteSatisfiable φ) := by
  classical
  constructor
  · intro complete φ consistent
    apply Classical.byContradiction
    intro noModel
    apply consistent (complete (neg φ) ?_)
    exact fun S s hs => noModel ⟨_, S, s, hs⟩
  · intro model φ valid
    apply Classical.byContradiction
    intro unprovable
    have h : Consistent base (neg φ) := fun doubleNeg =>
      unprovable (Derivable.of_prop_consequence base doubleNeg (fun _ => Classical.not_not.mp))
    obtain ⟨_, S, s, negated⟩ := model _ h
    exact negated (valid S s)

namespace Formula

/-- Finite conjunction with the same fixed truth constant as the calculus. -/
def conjunction {Agent Atom : Type} (base : Atom) (xs : List (Formula Agent Atom)) :=
  xs.foldr conj (truth base)

end Formula

namespace Derivable

variable {Agent Atom : Type} (p : Atom)
private abbrev Claim (Agent Atom : Type) := (Agent → Prop) × Formula Agent Atom

private def agents : List (Claim Agent Atom) → Agent → Prop
  | [] => fun _ => False
  | c :: cs => fun a => c.1 a ∨ agents cs a

private theorem mem_agents (cs : List (Claim Agent Atom)) (a : Agent) :
    agents cs a ↔ ∃ c ∈ cs, c.1 a := by
  induction cs with
  | nil => simp [agents]
  | cons c cs ih => simp [agents, ih]

-- The subgoals discharged here are purely truth-functional.
local macro "prop_step" : tactic => `(tactic|
  (intros; simp only [imp, conj, neg, propEval] at *; grind))

private theorem pool_next (cs : List (Claim Agent Atom))
    (disjoint : cs.Pairwise fun c d => ∀ a, c.1 a → d.1 a → False) :
    Derivable p (imp (conjunction p (cs.map fun c => next c.1 c.2))
      (next (agents cs) (conjunction p (cs.map Prod.snd)))) := by
  induction cs with
  | nil =>
    apply of_prop_consequence p (top (agents ([] : List (Claim Agent Atom))))
    intro v h
    exact Or.inr h
  | cons c cs ih =>
    obtain ⟨apart, rest⟩ := List.pairwise_cons.mp disjoint
    have split (a : Agent) (hc : c.1 a) (ht : agents cs a) : False := by
      obtain ⟨d, hd, had⟩ := (mem_agents cs a).mp ht
      exact apart d hd a hc had
    have combine := superadd (p := p) c.1 (agents cs) c.2 (conjunction p (cs.map Prod.snd)) split
    change Derivable p (imp (conj (next c.1 c.2) (conjunction p (cs.map fun d => next d.1 d.2)))
      (next (fun a => c.1 a ∨ agents cs a) (conj c.2 (conjunction p (cs.map Prod.snd)))))
    exact of_two_prop_consequences p (ih rest) combine (by prop_step)

/-- Lemma 31. Joint consistency of pairwise disjoint positive next claims
and a negative next claim implies consistency of their successor obligations.
The positive coalitions lie inside B, equivalently each is disjoint from B's
complement. The empty family of positive claims is included. -/
theorem disjoint_coalition_consistency (cs : List ((Agent → Prop) × Formula Agent Atom))
    (B : Agent → Prop) (η : Formula Agent Atom)
    (disjoint : cs.Pairwise fun c d => ∀ a, c.1 a → d.1 a → False)
    (inside : ∀ c ∈ cs, ∀ a, c.1 a → B a)
    (initial : Consistent p (conj (conjunction p (cs.map fun c => next c.1 c.2)) (neg (next B η)))) :
    Consistent p (conj (conjunction p (cs.map Prod.snd)) (neg η)) := by
  intro refutes
  let guard := conjunction p (cs.map Prod.snd)
  have entails : Derivable p (imp guard η) := of_prop_consequence p refutes (by unfold guard; prop_step)
  have inclusion : ∀ a, agents cs a → B a := by
    intro a ha
    obtain ⟨c, hc, h⟩ := (mem_agents cs a).mp ha
    exact inside c hc a h
  have within := next_coalition_mono p inclusion guard
  have pooled := pool_next p cs disjoint
  have toB := of_two_prop_consequences p pooled within
    (χ := imp (conjunction p (cs.map fun c => next c.1 c.2)) (next B guard))
    (by unfold guard; prop_step)
  exact initial (of_two_prop_consequences p toB (nextMono B entails) (by prop_step))

end Derivable
end ATL
