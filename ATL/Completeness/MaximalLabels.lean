import ATL.Completeness.ExtendedClosure
import ATL.Completeness.LocalLabels

/-! The finite family Γ of maximal ATL-consistent subsets of the extended
closure (Goranko and van Drimmelen, §4.3). Consistency is in the Hilbert
calculus. Propositional evaluations below treat modal heads as variables. -/
namespace ATL.NormalForm
namespace ExtendedClosure

variable {n : Nat} {Atom : Type} {x : NormalForm (Fin n) Atom}

/-- A formula for the class. The quotient relation identifies exactly the
representatives with the same propositional evaluation for every valuation. -/
noncomputable def representative (c : ExtendedClosure x) := (Quotient.exists_rep c).choose

noncomputable def formula (c : ExtendedClosure x) := interpretCombination x (representative c)

theorem eval_mk (e : Positive x.generators.length) (v : Formula (Fin n) Atom → Prop) :
    Formula.propEval v (formula (Quotient.mk (combinationSetoid x) e)) ↔
      Formula.propEval v (interpretCombination x e) :=
  Quotient.exact ((Quotient.exists_rep (Quotient.mk (combinationSetoid x) e)).choose_spec) v

/-- A covering list, used only through membership. -/
noncomputable def entries (x : NormalForm (Fin n) Atom) := (extendedClosure_finite x).choose

theorem mem_entries (c : ExtendedClosure x) : c ∈ entries x :=
  (extendedClosure_finite x).choose_spec c

noncomputable def members (S : ExtendedClosure x → Prop) := by
  classical exact (entries x).filter (fun c => decide (S c))

@[simp] theorem mem_members {S : ExtendedClosure x → Prop} {c} :
    c ∈ members S ↔ S c := by classical simp [members, mem_entries]

/-- Conjunction of a whole finite label, including the empty conjunction. -/
noncomputable def body (p : Atom) (S : ExtendedClosure x → Prop) :=
  Formula.conjunction p ((members S).map formula)

theorem eval_body (p : Atom) (S : ExtendedClosure x → Prop) (v) :
    Formula.propEval v (body p S) ↔ ∀ c, S c → Formula.propEval v (formula c) := by
  simp [body, Formula.propEval_conjunction]

private theorem consistent_subset (p : Atom) {S T : ExtendedClosure x → Prop}
    (h : ∀ c, S c → T c) (hc : Consistent p (body p T)) : Consistent p (body p S) := by
  apply Derivable.consistent_of_imp hc
  apply Derivable.taut
  intro v
  by_cases t : Formula.propEval v (body p T)
  · exact Or.inr <|
      (eval_body ..).mpr fun c hs => (eval_body ..).mp t c (h c hs)
  · exact Or.inl t

/-- Maximality is under ordinary inclusion of sets of closure classes. -/
structure Maximal (p : Atom) (S : ExtendedClosure x → Prop) : Prop where
  consistent : Consistent p (body p S)
  maximal : ∀ T, (∀ c, S c → T c) → Consistent p (body p T) → ∀ c, T c → S c

abbrev Gamma (p : Atom) (x : NormalForm (Fin n) Atom) :=
  {S : ExtendedClosure x → Prop // Maximal p S}

private def insertClass (a : ExtendedClosure x) (S : ExtendedClosure x → Prop) :=
  fun c => c = a ∨ S c

/-- Extend a consistent seed by examining the finite closure. If adjoining
a class is inconsistent, it stays inconsistent after further enlargements. -/
theorem extend (p : Atom) (S : ExtendedClosure x → Prop) (hS : Consistent p (body p S)) :
    ∃ g : Gamma p x, ∀ c, S c → g.val c := by
  classical
  have scan (xs : List (ExtendedClosure x)) (U : ExtendedClosure x → Prop)
      (hu : Consistent p (body p U)) :
      ∃ V, (∀ c, U c → V c) ∧ Consistent p (body p V) ∧
        ∀ a ∈ xs, Consistent p (body p (insertClass a V)) → V a := by
    induction xs generalizing U with
    | nil => exact ⟨U, fun _ => id, hu, by simp⟩
    | cons a xs ih =>
      by_cases good : Consistent p (body p (insertClass a U))
      · obtain ⟨V, inc, hv, old⟩ := ih _ good
        refine ⟨V, fun _ h => inc _ (.inr h), hv, ?_⟩
        intro c hc h
        rcases List.mem_cons.mp hc with rfl | hc
        · exact inc _ (.inl rfl)
        · exact old _ hc h
      · obtain ⟨V, inc, hv, old⟩ := ih U hu
        refine ⟨V, inc, hv, ?_⟩
        intro c hc h
        rcases List.mem_cons.mp hc with rfl | hc
        · exact False.elim (good (consistent_subset p (fun _ z => z.imp_right (inc _)) h))
        · exact old _ hc h
  obtain ⟨V, inc, hv, done⟩ := scan (entries x) S hS
  refine ⟨⟨V, hv, ?_⟩, inc⟩
  intro T incl ht a ha
  exact done a (mem_entries a) (consistent_subset p (fun c z => z.elim (fun e => e ▸ ha) (incl c)) ht)

/-- All consequences of a consistent formula that lie in the extended closure
fit together in one maximal label, even if the premise is outside the closure. -/
theorem extend_consequences {p : Atom} {R : Formula (Fin n) Atom} (hr : Consistent p R)
    (x : NormalForm (Fin n) Atom) :
    ∃ g : Gamma p x, ∀ c, Derivable p (.imp R (formula c)) → g.val c := by
  let S (c : ExtendedClosure x) := Derivable p (.imp R (formula c))
  apply extend p S
  apply Derivable.consistent_of_imp hr
  apply Derivable.conj_of_implications
  intro φ hφ
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hφ
  exact mem_members.mp hc

/-- A single propositional assignment reads all membership decisions of a
maximal label. Its existence uses Hilbert consistency of the full signed
list, including the negations of the excluded classes. -/
theorem valuation_of_maximal {p : Atom} (g : Gamma p x) :
    ∃ v, ∀ c, g.val c ↔ Formula.propEval v (formula c) := by
  classical
  let R := body p g.val
  let negatives := (members (fun c => ¬ g.val c)).map (fun c => (formula c).neg)
  let N := Formula.conjunction p negatives
  have excluded (c) (hc : ¬ g.val c) : Derivable p (.imp R (formula c).neg) := by
    have refutes : Derivable p (.neg (body p (insertClass c g.val))) := by
      apply Classical.byContradiction
      intro consistent
      exact hc (g.property.maximal _ (fun _ h => Or.inr h) consistent c (Or.inl rfl))
    apply Derivable.of_prop_consequence p refutes
    intro v h
    by_cases hr : Formula.propEval v R
    · apply Or.inr
      intro pos
      apply h
      exact (eval_body ..).mpr fun d hd =>
        hd.elim (fun eq => eq ▸ pos) ((eval_body ..).mp hr d)
    · exact Or.inl hr
  have entails : Derivable p (.imp R N) := by
    apply Derivable.conj_of_implications
    intro φ hφ
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hφ
    exact excluded c (mem_members.mp hc)
  have both : Consistent p (Formula.conj R N) := by
    apply Derivable.consistent_of_imp g.property.consistent
    apply Derivable.of_prop_consequence p entails
    intro v
    change Formula.propEval v (R.imp N) → Formula.propEval v (R.imp (R.conj N))
    simp only [Formula.imp, Formula.conj, Formula.propEval]
    grind
  have sat : ∃ v, Formula.propEval v R ∧ Formula.propEval v N := by
    apply Classical.byContradiction
    intro no
    apply both
    apply Derivable.taut
    intro v
    simp only [Formula.conj, Formula.propEval]
    grind
  obtain ⟨v, hr, hn⟩ := sat
  refine ⟨v, fun c => ⟨(eval_body ..).mp hr c, ?_⟩⟩
  intro pos
  exact Classical.byContradiction fun hc =>
    (Formula.propEval_conjunction ..).mp hn (formula c).neg
      (List.mem_map.mpr ⟨c, mem_members.mpr hc, rfl⟩) pos

private def selections {α : Type} : List α → List (List α)
  | [] => [[]]
  | a :: xs => let rest := selections xs; rest ++ rest.map (a :: ·)

private theorem filter_mem_selections {α : Type} (f : α → Bool) (xs : List α) :
    xs.filter f ∈ selections xs := by
  induction xs with
  | nil => simp [selections]
  | cons a xs ih =>
    cases h : f a <;> simp [selections, List.filter, h, ih]

theorem gamma_finite (p : Atom) (x : NormalForm (Fin n) Atom) :
    ∃ labels : List (Gamma p x), ∀ g, g ∈ labels := by
  classical
  let pick (ys : List (ExtendedClosure x)) : Option (Gamma p x) :=
    if h : Maximal p (· ∈ ys) then some ⟨_, h⟩ else none
  refine ⟨(selections (entries x)).filterMap pick, fun g => ?_⟩
  have eq : (· ∈ members g.val) = g.val := funext fun _ => propext mem_members
  have hm : Maximal p (· ∈ members g.val) := by rw [eq]; exact g.property
  refine List.mem_filterMap.mpr ⟨members g.val, filter_mem_selections .., ?_⟩
  simp only [pick, dif_pos hm, Option.some.injEq]
  exact Subtype.ext eq

end ExtendedClosure
end ATL.NormalForm
