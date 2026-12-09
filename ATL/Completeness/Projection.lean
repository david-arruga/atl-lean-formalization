import ATL.Completeness.LabelledSuccessors

/-! Projection with a retained context. In Lemmas 36–37 an auxiliary X
formula may lie outside the extended closure. A finite sequence of
propositional case splits suffices to keep it consistent with a full Γ-label. -/
namespace ATL.NormalForm.ExtendedClosure
variable {n : Nat} {Atom : Type} {x : NormalForm (Fin n) Atom} {p : Atom}

private theorem dual_generator {y : NormalForm (Fin n) Atom} (h : y ∈ x.generators) :
    y.dual ∈ x.generators := by
  apply (mem_generators ..).mpr
  rcases (mem_generators ..).mp h with h | ⟨A, φ, hh, B, b, rfl⟩
  · exact Or.inl ((closure_closed x).neg _ h)
  · exact Or.inr ⟨A, φ, hh, B, !b, rfl⟩

theorem exists_complement (c : ExtendedClosure x) :
    ∃ d : ExtendedClosure x, ∀ v, Formula.propEval v (formula d) ↔ ¬ Formula.propEval v (formula c) := by
  induction c using Quotient.inductionOn with
  | _ e =>
    induction e with
    | gen i =>
      refine ⟨ofGenerator (dual_generator (List.getElem_mem (l := x.generators) i.isLt)), fun v => ?_⟩
      rw [eval_generator, propEval_dual, eval_mk]
      rfl
    | meet e f ihe ihf =>
      obtain ⟨ce, he⟩ := ihe
      obtain ⟨cf, hf⟩ := ihf
      refine ⟨join ce cf, fun v => ?_⟩
      simp only [eval_join, he, hf, eval_mk]
      change _ ↔ ¬ Formula.propEval v ((interpretCombination x e).conj (interpretCombination x f))
      simp only [Formula.conj, Formula.propEval]; grind
    | join e f ihe ihf =>
      obtain ⟨ce, he⟩ := ihe
      obtain ⟨cf, hf⟩ := ihf
      refine ⟨meet ce cf, fun v => ?_⟩
      simp only [eval_meet, he, hf, eval_mk]
      change _ ↔ ¬ (Formula.propEval v (interpretCombination x e) ∨ Formula.propEval v (interpretCombination x f))
      grind

open Formula

local macro "prop_step" : tactic => `(tactic|
  (intros; simp only [imp, Formula.conj, propEval] at *; grind))

private theorem decide_list (xs : List (Formula (Fin n) Atom)) (R : Formula (Fin n) Atom)
    (hc : Consistent p R) : ∃ W, Consistent p W ∧ Derivable p (imp W R) ∧
      ∀ f ∈ xs, Derivable p (imp W f) ∨ Derivable p (imp W f.neg) := by
  classical
  induction xs generalizing R with
  | nil => exact ⟨R, hc, .taut _ (by prop_step), by simp⟩
  | cons f xs ih =>
    have split : Consistent p (Formula.conj R f) ∨ Consistent p (Formula.conj R f.neg) := by
      apply Classical.byContradiction
      intro h
      have pos : Derivable p (neg (Formula.conj R f)) := Classical.byContradiction fun c => h (.inl c)
      have negated : Derivable p (neg (Formula.conj R f.neg)) := Classical.byContradiction fun c => h (.inr c)
      exact hc (Derivable.of_two_prop_consequences p pos negated (by prop_step))
    rcases split with h | h <;> obtain ⟨W, hw, both, rest⟩ := ih _ h
    all_goals
      refine ⟨W, hw, Derivable.of_prop_consequence p both (by prop_step), ?_⟩
      intro c mem
      rcases List.mem_cons.mp mem with rfl | m
    · exact .inl (Derivable.of_prop_consequence p both (by prop_step))
    · exact rest _ m
    · exact .inr (Derivable.of_prop_consequence p both (by prop_step))
    · exact rest _ m

/-- Preserve the whole consistent premise together with the maximal label.
No assumption that R represents an element of the extended closure is needed. -/
theorem project_context (R : Formula (Fin n) Atom) (hc : Consistent p R) (x : NormalForm (Fin n) Atom) :
    ∃ g : Gamma p x, Consistent p (Formula.conj R (body p g.val)) := by
  obtain ⟨W, hw, root, decides⟩ := decide_list ((entries x).map formula) R hc
  obtain ⟨g, inc⟩ := extend_consequences hw x
  obtain ⟨v, reads⟩ := valuation_of_maximal g
  have allDecisions (c) (mem : g.val c) : Derivable p (imp W (formula c)) := by
    rcases decides _ (List.mem_map.mpr ⟨c, mem_entries c, rfl⟩) with yes | no
    · exact yes
    · obtain ⟨d, hd⟩ := exists_complement c
      have hd' : Derivable p (imp W (formula d)) :=
        Derivable.of_prop_consequence p no (fun u h => h.imp_right ((hd u).mpr))
      exact False.elim (((hd v).mp ((reads d).mp (inc d hd'))) ((reads c).mp mem))
  have entire : Derivable p (imp W (body p g.val)) := by
    apply Derivable.conj_of_implications
    intro f hf
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hf
    exact allDecisions c (mem_members.mp hc)
  exact ⟨g, Derivable.consistent_of_imp hw (Derivable.of_two_prop_consequences p root entire (by prop_step))⟩

private theorem body_member (g : Gamma p x) {c} (mem : g.val c) :
    Derivable p (imp (body p g.val) (formula c)) := by
  apply Derivable.taut
  intro v
  by_cases hb : propEval v (body p g.val)
  · exact Or.inr ((eval_body ..).mp hb c mem)
  · exact Or.inl hb

/-- A closure consequence of an external premise belongs to every label
jointly consistent with that premise. -/
theorem mem_of_context {R : Formula (Fin n) Atom} (g : Gamma p x)
    (hc : Consistent p (Formula.conj R (body p g.val))) (c : ExtendedClosure x)
    (d : Derivable p (imp R (formula c))) : g.val c := by
  apply Classical.byContradiction
  intro absent
  obtain ⟨negClass, opposite⟩ := exists_complement c
  obtain ⟨v, reads⟩ := valuation_of_maximal g
  have hn := (reads negClass).mpr ((opposite v).mpr fun h => absent ((reads c).mpr h))
  apply hc
  apply Derivable.of_two_prop_consequences p d (body_member g hn)
  intro w
  simp only [imp, Formula.conj, propEval, opposite]
  grind

/-- It suffices to check a syntactic implication against every Γ-label
jointly consistent with the possibly external antecedent. -/
theorem implication_of_projection (R : Formula (Fin n) Atom) (c : ExtendedClosure x)
    (test : ∀ g : Gamma p x, Consistent p (Formula.conj R (body p g.val)) → g.val c) :
    Derivable p (imp R (formula c)) := by
  apply Classical.byContradiction
  intro no
  have hc : Consistent p (Formula.conj R (formula c).neg) := fun h =>
    no (Derivable.of_prop_consequence p h (by prop_step))
  obtain ⟨g, hg⟩ := project_context _ hc x
  have reduced : Consistent p (Formula.conj R (body p g.val)) :=
    Derivable.consistent_of_imp hg (.taut _ (by prop_step))
  apply hg
  exact Derivable.of_prop_consequence p (body_member g (test g reduced)) (by prop_step)

end ATL.NormalForm.ExtendedClosure
