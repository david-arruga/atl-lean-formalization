import ATL.Completeness.TreeModel

/-! The Truth Lemma (Goranko and van Drimmelen, Lemma 43). Induct first
on normal formulas in cl⁺, then on positive combinations representing
the extended closure. The game used throughout is the one final tree. -/
namespace ATL.FinalTree
open NormalForm NormalForm.ExtendedClosure
variable {n : Nat} {Atom : Type} {p : Atom} {x : NormalForm (Fin n) Atom}
variable (initial : Gamma p x)

private theorem reads (a : Address x) :
    ∃ v, ∀ y ∈ x.generators, Has initial y a ↔ Formula.propEval v y.toFormula := by
  obtain ⟨v, h⟩ := valuation_of_maximal (label initial a)
  refine ⟨v, fun y gen => ?_⟩
  exact ⟨fun ⟨_, mem⟩ => (eval_generator gen v).mp ((h _).mp mem),
    fun yes => ⟨gen, (h _).mpr ((eval_generator gen v).mpr yes)⟩⟩

private theorem opposite {y : NormalForm (Fin n) Atom} (mem : y ∈ x.generators) (a : Address x) :
    Has initial y.dual a ↔ ¬ Has initial y a := by
  obtain ⟨v, h⟩ := reads initial a
  rw [h _ (dual_generator mem), h _ mem, propEval_dual]

private theorem both_signs {f : Bool → NormalForm (Fin n) Atom} {P : Prop}
    (b : Bool) (a : Address x) (sign : ∀ s, (f s).dual = f (!s))
    (gen : f b ∈ x.generators) (yes : Has initial (f false) a → P)
    (no : Has initial (f true) a → ¬ P) : Has initial (f b) a ↔ (if b then ¬ P else P) := by
  have pos : f false ∈ x.generators := by
    cases b
    · exact gen
    · simpa only [sign, Bool.not_true] using dual_generator gen
  have neg := opposite initial pos a
  rw [sign] at neg
  cases b <;> simp_all <;> grind

private theorem closure_gen {y : NormalForm (Fin n) Atom} (h : y ∈ x.closure) : y ∈ x.generators :=
  (mem_generators ..).mpr (.inl h)

private theorem boolean_child {y z : NormalForm (Fin n) Atom} (h : y ∈ x.generators)
    (hz : z ∈ y.booleanOperands) : z ∈ x.generators := by
  rcases (mem_generators ..).mp h with h | ⟨_, _, _, _, _, rfl⟩
  · exact closure_gen (boolean_operand_mem_closure h hz)
  · contradiction

private theorem temporal_child {y z : NormalForm (Fin n) Atom} (h : y ∈ x.generators)
    (hz : z ∈ y.temporalOperands) : z ∈ x.generators := by
  rcases (mem_generators ..).mp h with h | ⟨_, _, _, _, _, rfl⟩
  · exact closure_gen (temporal_operand_mem_closure h hz)
  · contradiction

private theorem next_child {A φ b} (h : next b A φ ∈ x.generators) : φ ∈ x.generators := by
  rcases (mem_generators ..).mp h with h | ⟨_, _, h, _, _, eq⟩
  · exact closure_gen (next_operand_mem_closure h)
  · cases eq; exact closure_gen (next_operand_mem_closure h)

theorem truth_generator (y : NormalForm (Fin n) Atom) (gen : y ∈ x.generators) (a : Address x) :
    Has initial y a ↔ (model initial).Satisfies y.toFormula a := by
  induction y generalizing a with
  | atom b q =>
    cases b
    · rfl
    · have h := dual_generator gen
      exact opposite initial (y := .atom false q) h a
  | disj φ ψ ihφ ihψ =>
    have hφ := boolean_child gen (z := φ) (by simp [booleanOperands])
    have hψ := boolean_child gen (z := ψ) (by simp [booleanOperands])
    obtain ⟨v, h⟩ := reads initial a
    change _ ↔ _ ∨ _
    rw [← ihφ hφ, ← ihψ hψ, h _ gen, h _ hφ, h _ hψ]; rfl
  | conj φ ψ ihφ ihψ =>
    have hφ := boolean_child gen (z := φ) (by simp [booleanOperands])
    have hψ := boolean_child gen (z := ψ) (by simp [booleanOperands])
    obtain ⟨v, h⟩ := reads initial a
    rw [show (NormalForm.conj φ ψ).toFormula = φ.toFormula.conj ψ.toFormula from rfl,
      Model.satisfies_conj, ← ihφ hφ, ← ihψ hψ, h _ gen, h _ hφ, h _ hψ]
    change Formula.propEval v (φ.toFormula.conj ψ.toFormula) ↔ _
    simp [Formula.conj, Formula.propEval]
  | next b A φ ih =>
    have child := next_child gen
    have result := both_signs initial (f := fun s => next s A φ)
      (P := (model initial).Satisfies (.next A φ.toFormula) a) b a (fun _ => rfl) gen
    have eq := result (fun h => ((model initial).satisfies_next_iff_cpre ..).mpr (by
      obtain ⟨m, hm⟩ := (local_at initial a).positive A φ h
      exact ⟨m, fun j hj => (ih child _).mp (hm j hj)⟩)) (by
      intro h win
      obtain ⟨m, hm⟩ := ((model initial).satisfies_next_iff_cpre ..).mp win
      obtain ⟨j, hj, refutes⟩ := (local_at initial a).negative A φ h m
      exact (opposite initial child _).mp refutes ((ih child _).mpr (hm j hj)))
    cases b <;> exact eq
  | always b A φ ih =>
    have child := temporal_child gen (z := φ) (by simp [temporalOperands])
    have result := both_signs initial (f := fun s => always s A φ)
      (P := (model initial).Satisfies (.always A φ.toFormula) a) b a (fun _ => rfl) gen
    have eq := result (by
      intro h
      obtain ⟨F, win⟩ := enforces_of_wins initial A a _ (realizes_always initial A φ a h)
      exact ⟨F, fun path out i => (ih child _).mp (win path out i)⟩) (by
      rintro h ⟨F, win⟩
      obtain ⟨path, out, i, bad, _⟩ := outcome_of_response initial A a _ (realizes_negAlways initial A φ a h) F
      exact (opposite initial child _).mp bad ((ih child _).mpr (win path out i)))
    cases b <;> exact eq
  | «until» b A φ ψ ihφ ihψ =>
    have hφ := temporal_child gen (z := φ) (by simp [temporalOperands])
    have hψ := temporal_child gen (z := ψ) (by simp [temporalOperands])
    have result := both_signs initial (f := fun s => NormalForm.until s A φ ψ)
      (P := (model initial).Satisfies (.until A φ.toFormula ψ.toFormula) a) b a (fun _ => rfl) gen
    have eq := result (by
      intro h
      obtain ⟨F, win⟩ := enforces_of_wins initial A a _ (realizes_until initial A φ ψ a h)
      refine ⟨F, fun path out => ?_⟩
      obtain ⟨i, goal, guard⟩ := win path out
      exact ⟨i, (ihψ hψ _).mp goal, fun j hj => (ihφ hφ _).mp (guard j hj)⟩) (by
      rintro h ⟨F, win⟩
      obtain ⟨path, out, blocked⟩ := outcome_of_response initial A a _ (realizes_negUntil initial A φ ψ a h) F
      obtain ⟨i, goal, guard⟩ := win path out
      obtain ⟨j, hj, bad⟩ := blocked i ((ihψ hψ _).mpr goal)
      exact (opposite initial hφ _).mp bad ((ihφ hφ _).mpr (guard j hj)))
    cases b <;> exact eq

/-- Lemma 43, in both directions, for every extended-closure class at
every address of the same model. -/
theorem truth (c : ExtendedClosure x) (a : Address x) :
    (label initial a).val c ↔ (model initial).Satisfies (formula c) a := by
  obtain ⟨v, h⟩ := valuation_of_maximal (label initial a)
  rw [h]
  have agrees (e : Positive x.generators.length) :
      Formula.propEval v (interpretCombination x e) ↔ (model initial).Satisfies (interpretCombination x e) a := by
    induction e with
    | gen i =>
      have mem : x.generators[i] ∈ x.generators := List.getElem_mem ..
      have hv := (h (ofGenerator mem)).trans (eval_generator mem v)
      have ht := truth_generator initial _ mem a
      exact hv.symm.trans ((show (label initial a).val (ofGenerator mem) ↔ Has initial x.generators[i] a from
        ⟨fun m => ⟨mem, m⟩, fun ⟨_, m⟩ => m⟩).trans ht)
    | meet e f he hf =>
      change Formula.propEval v ((interpretCombination x e).conj (interpretCombination x f)) ↔
        (model initial).Satisfies ((interpretCombination x e).conj (interpretCombination x f)) a
      rw [Model.satisfies_conj]
      simp only [Formula.conj, Formula.propEval]
      grind
    | join e f he hf => exact or_congr he hf
  exact agrees (representative c)

/-- A consistent normal formula is true at the root of its constructed tree. -/
theorem model_exists (p : Atom) (x : NormalForm (Fin n) Atom) (hc : Consistent p x.toFormula) :
    ∃ g : Gamma p x, (model g).Satisfies x.toFormula [] := by
  obtain ⟨g, hg⟩ := initial_exists p x hc
  exact ⟨g, (truth_generator g x hg.choose []).mp hg⟩

/-- Normalization preserves truth also on the infinite tree. -/
theorem satisfies_normalize {Agent State : Type} (M : Model Agent State Atom) (f : Formula Agent Atom) :
    M.Satisfies f.normalize.toFormula = M.Satisfies f := by
  induction f with
  | atom => rfl
  | neg f ih =>
    funext s
    exact propext ((satisfies_dual M s f.normalize).trans (not_congr (Iff.of_eq (congrFun ih s))))
  | disj f g ihf ihg =>
    change (fun s => M.Satisfies f.normalize.toFormula s ∨ M.Satisfies g.normalize.toFormula s) = _
    rw [ihf, ihg]; rfl
  | next A f ih =>
    change (fun s => M.Enforces A s (fun path => M.Satisfies f.normalize.toFormula (path 1))) = _
    rw [ih]; rfl
  | always A f ih =>
    change (fun s => M.Enforces A s (fun path => ∀ i, M.Satisfies f.normalize.toFormula (path i))) = _
    rw [ih]; rfl
  | «until» A f g ihf ihg =>
    change (fun s => M.Enforces A s (fun path => ∃ i, M.Satisfies g.normalize.toFormula (path i) ∧
      ∀ j < i, M.Satisfies f.normalize.toFormula (path j))) = _
    rw [ihf, ihg]; rfl

/-- Theorem 44. Every consistent formula in the original ATL syntax has
a model on the tree of finite joint-profile histories. -/
theorem tree_model_exists (p : Atom) (f : Formula (Fin n) Atom) (hc : Consistent p f) :
    ∃ g : Gamma p f.normalize, (model g).Satisfies f [] := by
  have hn : Consistent p f.normalize.toFormula :=
    Derivable.consistent_of_imp hc (Derivable.of_prop_consequence p (Derivable.normalize_equiv p f) (by
      intro v; simp only [Formula.equiv, Formula.conj, Formula.imp, Formula.propEval]; grind))
  obtain ⟨g, hg⟩ := model_exists p f.normalize hn
  exact ⟨g, satisfies_normalize (model g) f ▸ hg⟩

/-- The dual formulation of completeness supplies a particular tree and a
root refuting each underivable formula of the original language. -/
theorem countermodel_of_not_derivable (p : Atom) (f : Formula (Fin n) Atom) (h : ¬ Derivable p f) :
    ∃ g : Gamma p f.neg.normalize, ¬ (model g).Satisfies f [] := by
  apply tree_model_exists p f.neg
  exact fun refutes => h (Derivable.of_prop_consequence p refutes (fun _ => Classical.not_not.mp))

end ATL.FinalTree
