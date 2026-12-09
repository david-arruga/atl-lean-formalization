import ATL.Completeness.MaximalLabels

/-! Characteristic formulas for subsets of Γ (Goranko and van Drimmelen,
Lemma 35). The empty join and empty meet are built inside the extended
closure from the root formula and its normalized negation. -/
namespace ATL.NormalForm.ExtendedClosure

variable {n : Nat} {Atom : Type} {x : NormalForm (Fin n) Atom}

private theorem generator_index {y : NormalForm (Fin n) Atom} (h : y ∈ x.generators) :
    ∃ i : Fin x.generators.length, x.generators[i] = y := by
  obtain ⟨i, hi, eq⟩ := List.getElem_of_mem h
  exact ⟨⟨i, hi⟩, eq⟩

/-- Embed a cl⁺ member in the extended closure. -/
noncomputable def ofGenerator {y : NormalForm (Fin n) Atom} (h : y ∈ x.generators) :
    ExtendedClosure x := Quotient.mk _ (.gen (generator_index h).choose)

theorem eval_generator {y : NormalForm (Fin n) Atom} (h : y ∈ x.generators) (v) :
    Formula.propEval v (formula (ofGenerator h)) ↔ Formula.propEval v y.toFormula := by
  apply (eval_mk ..).trans
  change Formula.propEval v (x.generators[(generator_index h).choose].toFormula) ↔ _
  rw [(generator_index h).choose_spec]

/-- Extend a finite consistent normal label, such as a child of Lemma 33,
retaining every entry belonging to cl⁺ of the chosen root. -/
theorem extend_normal_label (p : Atom) (xs : List (NormalForm (Fin n) Atom))
    (hxs : Consistent p (labelFormula p xs)) (x : NormalForm (Fin n) Atom) :
    ∃ g : Gamma p x, ∀ y ∈ xs, ∀ hy : y ∈ x.generators, g.val (ofGenerator hy) := by
  obtain ⟨g, inc⟩ := extend_consequences hxs x
  refine ⟨g, fun y mem hy => inc _ ?_⟩
  apply Derivable.of_prop_consequence p (entails_member p mem)
  intro v h
  exact h.imp_right ((eval_generator hy v).mpr)

noncomputable def meet (a b : ExtendedClosure x) : ExtendedClosure x :=
  Quotient.mk _ (.meet (representative a) (representative b))

noncomputable def join (a b : ExtendedClosure x) : ExtendedClosure x :=
  Quotient.mk _ (.join (representative a) (representative b))

theorem eval_meet (a b : ExtendedClosure x) (v) :
    Formula.propEval v (formula (meet a b)) ↔
      Formula.propEval v (formula a) ∧ Formula.propEval v (formula b) := by
  apply (eval_mk ..).trans
  change Formula.propEval v ((formula a).conj (formula b)) ↔ _
  simp [Formula.conj, Formula.propEval]

theorem eval_join (a b : ExtendedClosure x) (v) :
    Formula.propEval v (formula (join a b)) ↔
      Formula.propEval v (formula a) ∨ Formula.propEval v (formula b) :=
  (eval_mk ..).trans Iff.rfl

private theorem root_mem (x : NormalForm (Fin n) Atom) : x ∈ x.closure :=
  (closure_closed x).sub x (by cases x <;> simp [subformulas])

private theorem root_gen (x : NormalForm (Fin n) Atom) : x ∈ x.generators :=
  (mem_generators ..).mpr (.inl (root_mem x))

private theorem dual_gen (x : NormalForm (Fin n) Atom) : x.dual ∈ x.generators :=
  (mem_generators ..).mpr (.inl ((closure_closed x).neg x (root_mem x)))

/-- An empty conjunction has value true for every propositional assignment. -/
noncomputable def top (x : NormalForm (Fin n) Atom) : ExtendedClosure x :=
  join (ofGenerator (root_gen x)) (ofGenerator (dual_gen x))

/-- An empty disjunction has value false for every propositional assignment. -/
noncomputable def bottom (x : NormalForm (Fin n) Atom) : ExtendedClosure x :=
  meet (ofGenerator (root_gen x)) (ofGenerator (dual_gen x))

noncomputable def meetAll (cs : List (ExtendedClosure x)) := cs.foldr meet (top x)
noncomputable def joinAll (cs : List (ExtendedClosure x)) := cs.foldr join (bottom x)

theorem eval_meetAll (cs : List (ExtendedClosure x)) (v) :
    Formula.propEval v (formula (meetAll cs)) ↔ ∀ c ∈ cs, Formula.propEval v (formula c) := by
  classical
  induction cs with
  | nil => simp [meetAll, top, eval_join, eval_generator, propEval_dual, Classical.em]
  | cons c cs ih => simpa [meetAll, eval_meet] using and_congr_right (fun _ : Formula.propEval v (formula c) => ih)

theorem eval_joinAll (cs : List (ExtendedClosure x)) (v) :
    Formula.propEval v (formula (joinAll cs)) ↔ ∃ c ∈ cs, Formula.propEval v (formula c) := by
  induction cs with
  | nil => simp [joinAll, bottom, eval_meet, eval_generator, propEval_dual]
  | cons c cs ih => simpa [joinAll, eval_join] using or_congr (Iff.rfl (a := Formula.propEval v (formula c))) ih

/-- The conjunction of one maximal label isolates it among all labels of Γ. -/
theorem mem_description_iff {p : Atom} (g t : Gamma p x) :
    g.val (meetAll (members t.val)) ↔ g = t := by
  obtain ⟨v, reads⟩ := valuation_of_maximal g
  rw [reads, eval_meetAll]
  constructor
  · intro h
    have incl (c) (hc : t.val c) : g.val c := (reads c).mpr (h c (mem_members.mpr hc))
    have back := t.property.maximal g.val incl g.property.consistent
    exact Subtype.ext (funext fun c => propext ⟨back c, incl c⟩)
  · rintro rfl c hc
    exact (reads c).mp (mem_members.mp hc)

/-- Lemma 35. Every subset of the finite family of maximal consistent
labels is defined by a class of formulas in the extended closure itself. -/
theorem characteristic_formula {p : Atom} (Y : Gamma p x → Prop) :
    ∃ χ : ExtendedClosure x, ∀ g : Gamma p x, g.val χ ↔ Y g := by
  classical
  obtain ⟨labels, covers⟩ := gamma_finite p x
  let selected := labels.filter (fun t => decide (Y t))
  let descriptions := selected.map (fun t => meetAll (members t.val))
  refine ⟨joinAll descriptions, fun g => ?_⟩
  obtain ⟨v, reads⟩ := valuation_of_maximal g
  rw [reads, eval_joinAll]
  constructor
  · rintro ⟨c, hc, holds⟩
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hc
    have eq := (mem_description_iff g t).mp ((reads _).mpr holds)
    simpa [selected, ← eq, covers] using ht
  · intro hg
    have mem : g ∈ selected := by simp [selected, covers, hg]
    exact ⟨_, List.mem_map.mpr ⟨g, mem, rfl⟩, (reads _).mp ((mem_description_iff g g).mpr rfl)⟩

end ATL.NormalForm.ExtendedClosure
