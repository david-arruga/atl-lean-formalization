import ATL.Completeness.FiniteTree
import ATL.Completeness.Characteristic

/-! Lift Lemma 33 to maximal labels. Reserve one action for a further
next-time request, whose operand may represent a characteristic formula. -/
namespace ATL.NormalForm.ExtendedClosure
variable {n : Nat} {Atom : Type} {x : NormalForm (Fin n) Atom} {p : Atom}

/-- Membership of a cl⁺ formula in a maximal label via its quotient class. -/
def displays (g : Gamma p x) (y : NormalForm (Fin n) Atom) :=
  ∃ h : y ∈ x.generators, g.val (ofGenerator h)

private def isNext : NormalForm (Fin n) Atom → Bool
  | .next .. => true
  | _ => false

/-- Distinct signed X-heads in cl⁺. Quotient formulas are used for Boolean
combinations; the move table counts the syntactic strategic requests. -/
noncomputable def nextHeads (x : NormalForm (Fin n) Atom) := by
  classical exact (x.generators.filter isNext).eraseDups

noncomputable def moveBound (x : NormalForm (Fin n) Atom) := (nextHeads x).length + 1

private theorem length_eraseDups_le {α : Type} [BEq α] (xs : List α) :
    xs.eraseDups.length ≤ xs.length := by
  cases xs with
  | nil => exact Nat.le_refl _
  | cons a xs =>
    rw [List.eraseDups_cons]
    exact Nat.succ_le_succ (Nat.le_trans (length_eraseDups_le _) (List.length_filter_le _ _))
termination_by xs.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le _ _)

theorem moveBound_le_generators (x : NormalForm (Fin n) Atom) :
    moveBound x ≤ x.generators.length + 1 := by
  classical
  exact Nat.succ_le_succ (Nat.le_trans (length_eraseDups_le _) (List.length_filter_le _ _))

private noncomputable def requests (g : Gamma p x) := by
  classical exact (nextHeads x).filter fun y => decide (displays g y)

private theorem next_mem_requests (g : Gamma p x) (b A φ) (h : displays g (.next b A φ)) :
    next b A φ ∈ requests g := by
  classical
  exact List.mem_filter.mpr ⟨List.mem_eraseDups.mpr (List.mem_filter.mpr ⟨h.choose, rfl⟩),
    by simpa using h⟩

private theorem next_operand {b A φ} (h : next b A φ ∈ x.generators) :
    φ ∈ x.closure := by
  rcases (mem_generators ..).mp h with h | ⟨_, _, h, _, _, eq⟩
  · exact next_operand_mem_closure h
  · cases eq
    exact next_operand_mem_closure h

private theorem count_le_length (xs : List (NormalForm (Fin n) Atom)) :
    OneStep.nextCount xs ≤ xs.length := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons a xs ih => cases a <;> simp [OneStep.nextCount] <;> omega

/-- Every implication from the required target to a closure formula
holds in the chosen child. This includes auxiliary targets outside cl⁺. -/
def carries (y : NormalForm (Fin n) Atom) (g : Gamma p x) :=
  ∀ c, Derivable p (.imp y.toFormula (formula c)) → g.val c

private theorem displays_of_carries {y : NormalForm (Fin n) Atom} {g : Gamma p x}
    (member : y ∈ x.generators) (h : carries y g) : displays g y := by
  refine ⟨member, h _ (.taut _ (fun v => ?_))⟩
  by_cases hy : Formula.propEval v y.toFormula
  · exact Or.inr ((eval_generator ..).mpr hy)
  · exact Or.inl hy

/-- With one auxiliary request consistent with the entire root label, choose
one family of maximal successor labels meeting both the root X-clauses and
the auxiliary request. Its target can be used via Hilbert implication. -/
theorem successors_with_request (g : Gamma p x) (b : Bool) (A : Fin n → Prop)
    (φ : NormalForm (Fin n) Atom)
    (hc : Consistent p (.conj (body p g.val) (next b A φ).toFormula)) :
    ∃ children : LabelledTree.Profile n (moveBound x) → Gamma p x,
      LocalConditions (MoveTable.game n (moveBound x) (by unfold moveBound; omega)) none
        (displays g) (fun j => displays (children j)) ∧
      LocalConditions (MoveTable.game n (moveBound x) (by unfold moveBound; omega)) none
        (· = next b A φ) (fun j y => carries y (children j)) := by
  classical
  let req := next b A φ
  let xs := req :: requests g
  have consistent : Consistent p (labelFormula p xs) := by
    apply Derivable.consistent_of_imp hc
    apply Derivable.taut
    intro v
    by_cases hr : Formula.propEval v (.conj (body p g.val) req.toFormula)
    · have hpair : Formula.propEval v (body p g.val) ∧ Formula.propEval v req.toFormula := by
        simpa [Formula.conj, Formula.propEval] using hr
      apply Or.inr
      apply (Formula.propEval_conjunction ..).mpr
      intro f hf
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hf
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hpair.2
      · obtain ⟨mem, included⟩ : displays g y := of_decide_eq_true (List.mem_filter.mp hy).2
        exact (eval_generator ..).mp ((eval_body ..).mp hpair.1 _ included)
    · exact Or.inl hr
  have room : OneStep.nextCount xs ≤ moveBound x := by
    have := count_le_length xs
    have size : (requests g).length ≤ (nextHeads x).length := List.length_filter_le ..
    simp [xs, moveBound] at *; omega
  have hk : 0 < moveBound x := Nat.zero_lt_succ _
  obtain ⟨ys, consistentChildren, localXs⟩ := OneStep.locally_consistent_tree p xs consistent _ hk room
  have extendChild j := extend_consequences (consistentChildren j) x
  let children j := (extendChild j).choose
  have preserves (j) (y) (hy : y ∈ ys j) : carries y (children j) := by
    intro c hc
    apply (extendChild j).choose_spec
    apply Derivable.of_two_prop_consequences p (entails_member p hy) hc
    intro v; simp only [Formula.imp, Formula.propEval]; grind
  refine ⟨children, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro B ψ h
    obtain ⟨m, hm⟩ := localXs.positive B ψ (.tail _ (next_mem_requests g _ _ _ h))
    have operand := next_operand h.choose
    exact ⟨m, fun j hj => displays_of_carries ((mem_generators ..).mpr (.inl operand))
      (preserves j ψ (hm j hj))⟩
  · intro B ψ h m
    obtain ⟨j, hj, hy⟩ := localXs.negative B ψ (.tail _ (next_mem_requests g _ _ _ h)) m
    have operand := (closure_closed x).neg ψ (next_operand h.choose)
    exact ⟨j, hj, displays_of_carries ((mem_generators ..).mpr (.inl operand)) (preserves _ _ hy)⟩
  · rintro B ψ eq
    have hm := localXs.positive B ψ (eq ▸ List.mem_cons_self ..)
    obtain ⟨m, forces⟩ := hm
    exact ⟨m, fun j hj => preserves _ _ (forces j hj)⟩
  · intro B ψ eq m
    obtain ⟨j, hj, hy⟩ := localXs.negative B ψ (eq ▸ List.mem_cons_self ..) m
    exact ⟨j, hj, preserves _ _ hy⟩

/-- Unconditional local extension. The spare request is the empty
coalition's guarantee of a tautology, derivable at every root. -/
theorem maximal_successors (g : Gamma p x) :
    ∃ b : LabelledTree.Profile n (moveBound x) → Gamma p x,
      LocalConditions (MoveTable.game n _ (Nat.zero_lt_succ _)) none (displays g)
        (fun j => displays (b j)) := by
  let tautology := NormalForm.disj x x.dual
  let empty : Fin n → Prop := fun _ => False
  have d : Derivable p (.imp (Formula.truth p) tautology.toFormula) := .taut _ (by
    intro v
    exact Or.inr (show Formula.propEval v x.toFormula ∨ Formula.propEval v x.dual.toFormula from
      (Classical.em _).imp_right ((propEval_dual v x).mpr)))
  have top := Derivable.mp (Derivable.top (p := p) empty) (Derivable.nextMono empty d)
  have hc : Consistent p (Formula.conj (body p g.val) (.next empty tautology.toFormula)) := by
    apply Derivable.consistent_of_imp g.property.consistent
    apply Derivable.of_prop_consequence p top
    intro v
    simp only [Formula.imp, Formula.conj, Formula.propEval]
    grind
  obtain ⟨b, loc, _⟩ := successors_with_request g false empty tautology hc
  exact ⟨b, loc⟩

end ATL.NormalForm.ExtendedClosure
