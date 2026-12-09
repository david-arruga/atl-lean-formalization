import ATL.Completeness.LocalConditions
import ATL.Deduction.Consistency

/-! Syntactic facts about the conjunction of a finite label. -/
namespace ATL.Formula

variable {Agent Atom : Type}

theorem propEval_conjunction (p : Atom) (v : Formula Agent Atom → Prop)
    (xs : List (Formula Agent Atom)) :
    propEval v (conjunction p xs) ↔ ∀ x ∈ xs, propEval v x := by
  classical
  induction xs with
  | nil => simp [conjunction, truth, propEval, Classical.em]
  | cons x xs ih =>
    change propEval v (conj x (conjunction p xs)) ↔ _
    simp [conj, propEval, ih]

end ATL.Formula

namespace ATL.Derivable

open Formula
variable {Agent Atom : Type} {p : Atom} {R : Formula Agent Atom}

theorem conj_of_implications {xs : List (Formula Agent Atom)}
    (entails : ∀ x ∈ xs, Derivable p (imp R x)) : Derivable p (imp R (conjunction p xs)) := by
  induction xs with
  | nil =>
    apply taut
    intro v
    exact Or.inr ((propEval_conjunction ..).mpr (by simp))
  | cons x xs ih =>
    have head := entails x (.head _)
    have tail := ih (fun y hy => entails y (.tail _ hy))
    apply of_two_prop_consequences p head tail
    intro v
    change _ → _ → propEval v (imp R (conj x (conjunction p xs)))
    simp only [imp, conj, propEval]
    grind

theorem consistent_of_imp {φ : Formula Agent Atom} (h : Consistent p R)
    (d : Derivable p (imp R φ)) : Consistent p φ :=
  fun refutes => h (of_two_prop_consequences p d refutes (by
    intro v; simp only [imp, propEval]; grind))

/-- The selected positive requests can be combined with one negative request
before applying Lemma 31. -/
theorem consistent_successor {cs : List ((Agent → Prop) × Formula Agent Atom)}
    {B : Agent → Prop} {η : Formula Agent Atom} (hR : Consistent p R)
    (positive : ∀ c ∈ cs, Derivable p (imp R (next c.1 c.2)))
    (negative : Derivable p (imp R (neg (next B η))))
    (apart : cs.Pairwise fun c d => ∀ a, c.1 a → d.1 a → False)
    (inside : ∀ c ∈ cs, ∀ a, c.1 a → B a) :
    Consistent p (conj (conjunction p (cs.map Prod.snd)) (neg η)) := by
  apply disjoint_coalition_consistency p cs B η apart inside
  apply consistent_of_imp hR
  apply of_two_prop_consequences p (conj_of_implications (R := R) (xs := cs.map fun c => next c.1 c.2) ?_) negative
  · intro v; simp only [imp, conj, propEval]; grind
  · intro x hx
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
    exact positive c hc

end ATL.Derivable

namespace ATL.NormalForm
variable {Agent Atom : Type}

/-- Consistency of a finite label uses the conjunction of its members
in the fixed-atom Hilbert calculus. -/
def labelFormula (p : Atom) (xs : List (NormalForm Agent Atom)) :=
  Formula.conjunction p (xs.map toFormula)

theorem entails_member (p : Atom) {xs : List (NormalForm Agent Atom)} {x} (hx : x ∈ xs) :
    Derivable p (.imp (labelFormula p xs) x.toFormula) := by
  apply Derivable.taut
  intro v
  by_cases h : Formula.propEval v (labelFormula p xs)
  · exact Or.inr ((Formula.propEval_conjunction ..).mp h _ (List.mem_map.mpr ⟨_, hx, rfl⟩))
  · exact Or.inl h

/-- At the grand coalition the negative request can be entered in the positive
table as an empty-coalition requirement with the normalized opposite target. -/
theorem grand_negative_to_empty (p : Atom) (φ : NormalForm Agent Atom) :
    Derivable p (.imp (.neg (.next (fun _ => True) φ.toFormula))
      (.next (fun _ => False) φ.dual.toFormula)) := by
  have normalizeNeg : Derivable p (.imp (.neg φ.toFormula) φ.dual.toFormula) :=
    .taut _ (fun v => Classical.or_iff_not_imp_left.mpr (by
      intro h
      exact (propEval_dual v φ).mpr (Classical.not_not.mp h)))
  apply Derivable.of_two_prop_consequences p (Derivable.grand_next_duality p φ.toFormula)
    (Derivable.nextMono (fun _ => False) normalizeNeg)
  intro v
  simp only [Formula.equiv, Formula.conj, Formula.imp, Formula.propEval]
  grind

end ATL.NormalForm
