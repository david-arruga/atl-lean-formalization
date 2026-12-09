import ATL.Completeness.FinalTree

/-! The fixed-point axioms inside a maximal label, including their two
negative forms. Only formulas required by the closure rules are queried. -/
namespace ATL.NormalForm.ExtendedClosure
open Formula
variable {n : Nat} {Atom : Type} {p : Atom} {x : NormalForm (Fin n) Atom}

private theorem read_theorem (g : Gamma p x) {H : Formula (Fin n) Atom} (d : Derivable p H) :
    ∃ v, propEval v H ∧ ∀ y ∈ x.closure, displays g y ↔ propEval v y.toFormula := by
  classical
  have consistent : Consistent p (Formula.conj (body p g.val) H) :=
    Derivable.consistent_of_imp g.property.consistent (Derivable.of_prop_consequence p d (by
      intro v; simp only [imp, Formula.conj, propEval]; grind))
  have sat : ∃ v, propEval v (body p g.val) ∧ propEval v H := by
    apply Classical.byContradiction
    intro no
    apply consistent
    apply Derivable.taut
    intro v; simp only [Formula.conj, propEval]; grind
  obtain ⟨v, hb, hd⟩ := sat
  obtain ⟨w, original⟩ := valuation_of_maximal g
  refine ⟨v, hd, fun y hy => ?_⟩
  have gen : y ∈ x.generators := (mem_generators ..).mpr (.inl hy)
  let c := ofGenerator gen
  constructor
  · rintro ⟨_, mem⟩
    exact (eval_generator gen v).mp ((eval_body ..).mp hb c mem)
  · intro yes
    refine ⟨gen, Classical.byContradiction (fun absent => ?_)⟩
    obtain ⟨negated, opposite⟩ := exists_complement c
    have mem := (original negated).mpr ((opposite w).mpr (fun h => absent ((original c).mpr h)))
    exact (opposite v).mp ((eval_body ..).mp hb _ mem) ((eval_generator gen v).mpr yes)

private theorem temporal_mem {g : Gamma p x} {e} (h : displays g e) (ext : e.temporalOperands ≠ []) :
    e ∈ x.closure := by
  rcases (mem_generators ..).mp h.choose with h | ⟨_, _, _, _, _, rfl⟩
  · exact h
  · contradiction

private theorem next_mem {e z : NormalForm (Fin n) Atom} (h : e ∈ x.closure)
    (eq : e.continuation = some z) : z ∈ x.closure := (closure_closed x).step _ _ h eq

theorem unfold_until (g : Gamma p x) {A φ ψ} (h : displays g (.until false A φ ψ)) :
    displays g ψ ∨ displays g φ ∧ displays g (.next false A (.until false A φ ψ)) := by
  have m := temporal_mem h (by simp [temporalOperands])
  obtain ⟨v, fp, read⟩ := read_theorem g (Derivable.fpUntil A φ.toFormula ψ.toFormula)
  rw [read ψ (temporal_operand_mem_closure m (by simp [temporalOperands])),
      read φ (temporal_operand_mem_closure m (by simp [temporalOperands])), read _ (next_mem m rfl)]
  have he : propEval v (.until A φ.toFormula ψ.toFormula) := (read _ m).mp h
  change _ ∨ _ ∧ propEval v (.next A (.until A φ.toFormula ψ.toFormula))
  simp only [Formula.equiv, Formula.conj, imp, propEval] at *
  grind

theorem unfold_negAlways (g : Gamma p x) {A φ} (h : displays g (.always true A φ)) :
    displays g φ.dual ∨ displays g (.next true A (.always false A φ)) := by
  have m := temporal_mem h (by simp [temporalOperands])
  obtain ⟨v, fp, read⟩ := read_theorem g (Derivable.fpAlways A φ.toFormula)
  rw [read _ ((closure_closed x).neg _ (temporal_operand_mem_closure m (by simp [temporalOperands]))),
      propEval_dual, read _ (next_mem m rfl)]
  have he : ¬ propEval v (.always A φ.toFormula) := (read _ m).mp h
  change _ ∨ ¬ propEval v (.next A (.always A φ.toFormula))
  simp only [Formula.equiv, Formula.conj, imp, propEval] at *
  grind

theorem unfold_always (g : Gamma p x) {A φ} (h : displays g (.always false A φ)) :
    displays g φ ∧ displays g (.next false A (.always false A φ)) := by
  have m := temporal_mem h (by simp [temporalOperands])
  obtain ⟨v, fp, read⟩ := read_theorem g (Derivable.fpAlways A φ.toFormula)
  rw [read _ (temporal_operand_mem_closure m (by simp [temporalOperands])), read _ (next_mem m rfl)]
  have he : propEval v (.always A φ.toFormula) := (read _ m).mp h
  change _ ∧ propEval v (.next A (.always A φ.toFormula))
  simp only [Formula.equiv, Formula.conj, imp, propEval] at *
  grind

theorem unfold_negUntil (g : Gamma p x) {A φ ψ} (h : displays g (.until true A φ ψ)) :
    displays g ψ.dual ∧ (displays g φ.dual ∨ displays g (.next true A (.until false A φ ψ))) := by
  have m := temporal_mem h (by simp [temporalOperands])
  obtain ⟨v, fp, read⟩ := read_theorem g (Derivable.fpUntil A φ.toFormula ψ.toFormula)
  have guard : φ ∈ x.closure := temporal_operand_mem_closure m (by simp [temporalOperands])
  have target : ψ ∈ x.closure := temporal_operand_mem_closure m (by simp [temporalOperands])
  rw [read _ ((closure_closed x).neg _ target), read _ ((closure_closed x).neg _ guard),
      propEval_dual, propEval_dual, read _ (next_mem m rfl)]
  have he : ¬ propEval v (.until A φ.toFormula ψ.toFormula) := (read _ m).mp h
  change _ ∧ (_ ∨ ¬ propEval v (.next A (.until A φ.toFormula ψ.toFormula)))
  simp only [Formula.equiv, Formula.conj, imp, propEval] at *
  grind

end ATL.NormalForm.ExtendedClosure
