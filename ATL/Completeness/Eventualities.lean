import ATL.Completeness.RealizationTrees
import ATL.Completeness.Projection

/-! Finite-tree realization of the two ATL eventualities. The characteristic
formula names roots with an actual realizing tree; this supplies a witness
at each selected child when the strategies are glued. -/
namespace ATL.NormalForm.ExtendedClosure
open Formula LabelledTree
variable {n : Nat} {Atom : Type} {p : Atom} {x : NormalForm (Fin n) Atom}

private abbrev positiveBound (x : NormalForm (Fin n) Atom) : 0 < moveBound x := Nat.zero_lt_succ _
private abbrev Wins (p : Atom) (x : NormalForm (Fin n) Atom) (e : NormalForm (Fin n) Atom) :=
  WinningRoot (positiveBound x) (displays (p := p) (x := x)) e

local macro "bool_step" : tactic => `(tactic|
  (intros; simp only [Formula.equiv, Formula.conj, Formula.imp, Formula.propEval] at *; grind))

private theorem context_displays {R : Formula (Fin n) Atom} (g : Gamma p x)
    (hc : Consistent p (Formula.conj R (body p g.val))) {y : NormalForm (Fin n) Atom}
    (hy : y ∈ x.generators) (d : Derivable p (imp R y.toFormula)) : displays g y := by
  refine ⟨hy, mem_of_context g hc _ ?_⟩
  exact Derivable.of_prop_consequence p d (fun v h => h.imp_right ((eval_generator hy v).mpr))

private theorem consequence_of_display (g : Gamma p x) {e : NormalForm (Fin n) Atom}
    (he : displays g e) (c : ExtendedClosure x) (d : Derivable p (imp e.toFormula (formula c))) :
    g.val c := by
  obtain ⟨hy, mem⟩ := he
  apply mem_of_context g _ c d
  apply Derivable.consistent_of_imp g.property.consistent
  apply Derivable.taut
  intro v
  by_cases hb : propEval v (body p g.val)
  · have := (eval_generator hy v).mp ((eval_body ..).mp hb _ mem)
    apply Or.inr
    simpa [Formula.conj, propEval] using And.intro this hb
  · exact Or.inl hb

private theorem target_back (c : ExtendedClosure x) :
    Derivable p (imp (formula c).normalize.toFormula (formula c)) :=
  Derivable.of_prop_consequence p (Derivable.normalize_equiv p (formula c)) (by bool_step)

/-- Under a positive auxiliary X request, one move sends every compatible
profile to a maximal label containing the requested closure class. -/
private theorem positive_layer (g : Gamma p x) (A : Fin n → Prop) (c : ExtendedClosure x)
    {R : Formula (Fin n) Atom} (ctx : Consistent p (Formula.conj R (body p g.val)))
    (d : Derivable p (imp R (.next A (formula c)))) :
    ∃ b : Profile n (moveBound x) → Gamma p x,
      LocalConditions (MoveTable.game n _ (positiveBound x)) none (displays g) (fun j => displays (b j)) ∧
      ∃ m : Move A (moveBound x), ∀ j, (MoveTable.game n _ (positiveBound x)).Compatible A none m j →
        (b j).val c := by
  let q := (formula c).normalize
  have normalize : Derivable p (imp (formula c) q.toFormula) :=
    Derivable.of_prop_consequence p (Derivable.normalize_equiv p (formula c)) (by bool_step)
  have hc : Consistent p (Formula.conj (body p g.val) (.next A q.toFormula)) := by
    apply Derivable.consistent_of_imp ctx
    exact Derivable.of_two_prop_consequences p d (Derivable.nextMono A normalize) (by bool_step)
  obtain ⟨b, localStep, extra⟩ := successors_with_request g false A q hc
  obtain ⟨m, hm⟩ := extra.positive A q rfl
  exact ⟨b, localStep, m, fun j hj => hm j hj c (target_back c)⟩

/-- Under a negative auxiliary X request, every candidate move has a
compatible reply whose maximal label contains the requested class. -/
private theorem negative_layer (g : Gamma p x) (A : Fin n → Prop) (c : ExtendedClosure x)
    {R : Formula (Fin n) Atom} (ctx : Consistent p (Formula.conj R (body p g.val)))
    (d : Derivable p (imp R (.neg (.next A (formula c).neg)))) :
    ∃ b : Profile n (moveBound x) → Gamma p x,
      LocalConditions (MoveTable.game n _ (positiveBound x)) none (displays g) (fun j => displays (b j)) ∧
      ∀ m : Move A (moveBound x), ∃ j, (MoveTable.game n _ (positiveBound x)).Compatible A none m j ∧
        (b j).val c := by
  let q := (formula c).normalize
  have normalize : Derivable p (imp q.dual.toFormula (formula c).neg) := by
    apply Derivable.of_prop_consequence p (Derivable.normalize_equiv p (formula c))
    intro v
    unfold q
    simp only [Formula.equiv, Formula.conj, imp, propEval, propEval_dual]
    grind
  have hc : Consistent p (Formula.conj (body p g.val) (.neg (.next A q.dual.toFormula))) := by
    apply Derivable.consistent_of_imp ctx
    exact Derivable.of_two_prop_consequences p d (Derivable.nextMono A normalize) (by bool_step)
  obtain ⟨b, localStep, extra⟩ := successors_with_request g true A q.dual hc
  refine ⟨b, localStep, fun m => ?_⟩
  obtain ⟨j, hj, carry⟩ := extra.negative A q.dual rfl m
  rw [dual_dual] at carry
  exact ⟨j, hj, carry c (target_back c)⟩

private theorem temporal_operand {e z : NormalForm (Fin n) Atom}
    (member : e ∈ x.generators) (hz : z ∈ e.temporalOperands) : z ∈ x.closure := by
  rcases (mem_generators ..).mp member with h | ⟨_, _, _, _, _, rfl⟩
  · exact temporal_operand_mem_closure h hz
  · contradiction

theorem winning_until (p : Atom) (x : NormalForm (Fin n) Atom) (A : Fin n → Prop)
    (φ ψ : NormalForm (Fin n) Atom)
    (g : Gamma p x) (he : displays g (.until false A φ ψ)) : Wins p x (.until false A φ ψ) g := by
  have guard : φ ∈ x.generators := (mem_generators ..).mpr (.inl
    (temporal_operand he.choose (by simp [temporalOperands])))
  have goal : ψ ∈ x.generators := (mem_generators ..).mpr (.inl
    (temporal_operand he.choose (by simp [temporalOperands])))
  obtain ⟨c, meaning⟩ := characteristic_formula (Wins p x (.until false A φ ψ))
  apply (meaning g).mp ∘ consequence_of_display g he c
  apply Derivable.until_induction
  have now : Derivable p (imp ψ.toFormula (formula c)) := by
    apply implication_of_projection
    intro u ctx
    exact (meaning u).mpr (winning_until_now _ _ (context_displays u ctx goal (.taut _ (by bool_step))))
  have later : Derivable p (imp (Formula.conj φ.toFormula (.next A (formula c))) (formula c)) := by
    apply implication_of_projection
    intro u ctx
    have guarded := context_displays u ctx guard (.taut _ (by bool_step))
    obtain ⟨b, loc, m, hm⟩ := positive_layer u A c ctx (.taut _ (by bool_step))
    exact (meaning u).mpr (winning_until_step _ _ guarded b loc ⟨m, fun j hj => (meaning _).mp (hm j hj)⟩)
  exact Derivable.of_two_prop_consequences p now later (by bool_step)

theorem winning_negAlways (p : Atom) (x : NormalForm (Fin n) Atom) (A : Fin n → Prop)
    (φ : NormalForm (Fin n) Atom) (g : Gamma p x)
    (he : displays g (.always true A φ)) : Wins p x (.always true A φ) g := by
  have goal : φ.dual ∈ x.generators := (mem_generators ..).mpr (.inl
    ((closure_closed x).neg φ (temporal_operand he.choose (by simp [temporalOperands]))))
  obtain ⟨c, meaning⟩ := characteristic_formula (Wins p x (.always true A φ))
  apply (meaning g).mp ∘ consequence_of_display g he c
  have now : Derivable p (imp φ.toFormula.neg (formula c)) := by
    apply implication_of_projection
    intro u ctx
    have d : Derivable p (imp φ.toFormula.neg φ.dual.toFormula) := .taut _ (by
      intro v; simp only [imp, propEval, propEval_dual]; grind)
    exact (meaning u).mpr (winning_negAlways_now _ _ (context_displays u ctx goal d))
  have later : Derivable p (imp (.neg (.next A (formula c).neg)) (formula c)) := by
    apply implication_of_projection
    intro u ctx
    obtain ⟨b, loc, reply⟩ := negative_layer u A c ctx (.taut _ (by bool_step))
    apply (meaning u).mpr
    apply winning_negAlways_step _ _ b loc
    intro m
    obtain ⟨j, hj, contains⟩ := reply m
    exact ⟨j, hj, (meaning _).mp contains⟩
  have step : Derivable p (imp (formula c).neg (Formula.conj φ.toFormula (.next A (formula c).neg))) :=
    Derivable.of_two_prop_consequences p now later (by bool_step)
  have safe := Derivable.always_induction p A step
  change Derivable p (imp (.neg (.always A φ.toFormula)) (formula c))
  exact Derivable.of_prop_consequence p safe (by bool_step)

/-- The statement of Lemmas 36–37 for either eventuality. All interior
nodes branch over the very same k^n profiles. If the root omits the
eventuality the one-node tree suffices. -/
theorem eventuality_realization (p : Atom) (x : NormalForm (Fin n) Atom)
    (e : NormalForm (Fin n) Atom) (eventual : e.fulfilment.isSome) (g : Gamma p x) :
    ∃ t : LabelledTree (Profile n (moveBound x)) (Gamma p x), t.root = g ∧
      LocallyConsistent (Nat.zero_lt_succ _) displays t ∧
      (displays g e → Realizes (Nat.zero_lt_succ _) displays t e) := by
  classical
  by_cases present : displays g e
  · have win : Wins p x e g := by
      cases e with
      | «until» b A φ ψ => cases b <;> first | exact winning_until p x A φ ψ g present | contradiction
      | always b A φ => cases b <;> first | exact winning_negAlways p x A φ g present | contradiction
      | _ => contradiction
    obtain ⟨t, root, localTree, realizes⟩ := win
    exact ⟨t, root, localTree, fun _ => realizes⟩
  · exact ⟨.leaf g, rfl, trivial, False.elim ∘ present⟩

/-- Definition 38 and Lemma 39, with a proper first layer even when a
present eventuality is fulfilled immediately. This guarantees progress
when components are later attached at the leaves of a growing tree. -/
theorem component_exists (p : Atom) (x : NormalForm (Fin n) Atom) (e : NormalForm (Fin n) Atom)
    (eventual : e.fulfilment.isSome) (g : Gamma p x) :
    ∃ b : Profile n (moveBound x) → LabelledTree (Profile n (moveBound x)) (Gamma p x),
      LocallyConsistent (Nat.zero_lt_succ _) displays (.fork g b) ∧
      (displays g e → Realizes (Nat.zero_lt_succ _) displays (.fork g b) e) ∧
      (¬ displays g e → ∀ j, ∃ y, b j = .leaf y) := by
  classical
  by_cases present : displays g e
  case neg =>
    obtain ⟨b, localStep⟩ := maximal_successors g
    exact ⟨fun j => .leaf (b j), ⟨localStep, fun _ => trivial⟩, False.elim ∘ present,
      fun _ j => ⟨b j, rfl⟩⟩
  obtain ⟨t, hr, loc, win⟩ := eventuality_realization p x e eventual g
  cases t with
  | fork s b =>
    cases hr
    exact ⟨b, loc, win, fun h => False.elim (h present)⟩
  | leaf s =>
    cases hr
    obtain ⟨children, localStep⟩ := maximal_successors s
    refine ⟨fun j => .leaf (children j), ⟨localStep, fun _ => trivial⟩, ?_, fun _ j => ⟨children j, rfl⟩⟩
    intro _
    have now := win present
    cases e with
    | «until» b A φ ψ =>
      cases b
      · exact (realizes_until_fork ..).mpr (.inl ((realizes_until_leaf ..).mp now))
      · contradiction
    | always b A φ =>
      cases b
      · contradiction
      · exact (realizes_negAlways_fork ..).mpr (.inl ((realizes_negAlways_leaf ..).mp now))
    | _ => contradiction

end ATL.NormalForm.ExtendedClosure
