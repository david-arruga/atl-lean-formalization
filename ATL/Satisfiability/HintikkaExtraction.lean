import ATL.Satisfiability.HintikkaCycle

/-! A single arena realizes every request. On its image-finite game,
truth transfers to positional semantics without changing the state. -/
namespace ATL.Hintikka.Tableau.Board.Cycle
open Form
variable {n k : Nat} {P S : Type} {B : Board n P S} (R : Cycle B k)
  {C : Fin n → Prop} {a b : F n P} {z : State S k}

def labels (B : Board n P S) (k : Nat) : Labels (Fin n) (State S k) P :=
  fun s => B.label s.1

theorem enforce (h : B.label z.1 (next C a)) {Y : State S k → Prop}
    (pass : ∀ v, B.yes z.1 C a v → Y (R.child z v)) : R.game.cpre C Y z := by
  obtain ⟨m,e⟩ := B.yes_force h
  exact ⟨m,fun v c => pass v (e v c)⟩

theorem oppose (h : B.label z.1 (neg (next C a))) {Y : State S k → Prop}
    (pass : ∀ v, B.no z.1 C a v → Y (R.child z v)) :
    ∃ c : R.game.CompletionMove C z, ∀ m, Y (R.game.next z (c m).val) :=
  ⟨fun m => ⟨_,(B.no_reply h m).choose_spec.1⟩,fun m => pass _ (B.no_reply h m).choose_spec.2⟩

theorem fulfil (d : B.label z.1 («until» C a b)) :
    R.game.reachUntil C (fun y => B.label y.1 a) (fun y => B.label y.1 b) z := by
  refine R.service («until» C a b) (R.game.reachUntil C _ _) ?_ ?_ z d ?_
  · intro y h e
    rw [Game.reachUntil_unfold]
    exact .inl (Classical.byContradiction fun m => e ⟨h,m⟩)
  · intro y h g
    rw [Game.reachUntil_unfold]
    exact .inr ⟨(until_step h).1,R.enforce (until_step h).2 g⟩
  · exact fun y v _ e => yes_child (R.edge y v) e

theorem failure (d : B.label z.1 (neg (always C a))) :
    ¬ R.game.safe C (fun y => ¬ B.label y.1 (neg a)) z := by
  refine R.service (neg (always C a))
    (fun y => ¬ R.game.safe C (fun u => ¬ B.label u.1 (neg a)) y) ?_ ?_ z d ?_
  · intro y h e safe
    exact e ⟨h,((R.game.safe_unfold ..).mp safe).1⟩
  · intro y h g safe
    obtain ⟨m,k⟩ := ((R.game.safe_unfold ..).mp safe).2
    obtain ⟨v,u,w⟩ := B.no_reply (fail_step h) m
    exact g v w (k v u)
  · exact fun y v h e => no_child (R.edge y v) (fail_step h) e

theorem structure_of_cycle : Structure R.game (labels B k) where
  consistent y := B.valid y.1
  closed y := B.saturated y.1
  next y _ _ h := R.enforce h fun v e => yes_child (R.edge y v) e
  counter y _ f h := R.oppose (Y := fun t => B.label t.1 (neg f)) h fun v e => no_child (R.edge y v) h e
  fulfil _ _ _ _ h := R.fulfil h
  failure y C a h := by
    apply (R.game.coStrategy_iff_completion C y (fun u =>
      ∃ i, B.label (u i).1 (neg a))).mp
    obtain ⟨c,r⟩ := (R.game.not_safe_iff_coStrategy C _ y).mp (R.failure h)
    refine ⟨c,fun u play => ?_⟩
    obtain ⟨i,t⟩ := r u play
    exact ⟨i,Classical.byContradiction t⟩

theorem positional (d : B.label z.1 a) :
    (expand R.game (labels B k)).SatisfiesPositional (core a) z := by
  rw [Model.satisfiesPositional_eq_of_imageFinite _ R.image]
  exact (truth R.structure_of_cycle a z).1 d

end ATL.Hintikka.Tableau.Board.Cycle
