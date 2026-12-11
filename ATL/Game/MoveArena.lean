import ATL.Game.TurnBased

/-! AHK §5.1, Proposition 5.1. A round consists of a coalition proposal
followed by selection of one compatible successor. -/
namespace ATL.Game.MoveArena
variable {Agent State : Type} (G : Game Agent State) (A : Agent → Prop)

inductive Node where
  | original (s : State)
  | pending (s : State) (m : G.CoalitionMove A s)

private def Action : Node G A → Bool → Type
  | .original s, false => G.CoalitionMove A s
  | .pending s m, true => {t : State // G.moveOutcome A s m t}
  | _, _ => Unit

def arena : Game Bool (Node G A) where
  Action := Action G A
  actionNonempty x b := by
    cases x with
    | original s =>
      cases b
      · exact ⟨fun a _ => Classical.choice (G.actionNonempty s a)⟩
      · exact ⟨()⟩
    | pending s m =>
      cases b
      · exact ⟨()⟩
      · obtain ⟨t, ht⟩ := G.moveOutcome_nonempty A s m
        exact ⟨⟨t, ht⟩⟩
  next x j := match x with
    | .original s => .pending s (j false)
    | .pending _ _ => .original (j true).val

theorem turnBased : (arena G A).TurnBased := by
  intro x
  cases x with
  | original s => exact ⟨false, fun b hb => by cases b <;> first | contradiction | exact inferInstanceAs (Subsingleton Unit)⟩
  | pending s m => exact ⟨true, fun b hb => by cases b <;> first | contradiction | exact inferInstanceAs (Subsingleton Unit)⟩

abbrev protagonist : Bool → Prop := (· = false)

theorem cpre_original (Y : Node G A → Prop) (s : State) :
    (arena G A).cpre protagonist Y (.original s) ↔ ∃ m, Y (.pending s m) := by
  have ctrl : (arena G A).Controls (.original s) false :=
    fun _ _ h => congrArg (Node.pending s) h
  rw [ctrl.cpre_of_member (C := protagonist) rfl]
  constructor
  · rintro ⟨j, h⟩
    exact ⟨j false, h⟩
  · rintro ⟨m, h⟩
    exact ⟨(fun | false => m | true => ()), h⟩

theorem cpre_pending (Y : Node G A → Prop) (s : State) (m : G.CoalitionMove A s) :
    (arena G A).cpre protagonist Y (.pending s m) ↔
      ∀ t, G.moveOutcome A s m t → Y (.original t) := by
  have ctrl : (arena G A).Controls (.pending s m) true :=
    fun _ _ h => congrArg (fun r : {t // G.moveOutcome A s m t} => Node.original r.val) h
  rw [ctrl.cpre_of_nonmember (C := protagonist) (by decide : ¬ protagonist true)]
  constructor
  · intro h t ht
    exact h (fun | false => () | true => ⟨t, ht⟩)
  · intro h j
    exact h (j true).val (j true).property

/-- At original states use P. At auxiliary states use the specified truth value. -/
def liftRegion (P : State → Prop) (aux : Prop) : Node G A → Prop
  | .original s => P s
  | .pending _ _ => aux

private def extend (P : State → Prop) : Node G A → Prop
  | .original s => P s
  | .pending s m => ∀ t, G.moveOutcome A s m t → P t

private theorem proposals (P : State → Prop) (s : State) :
    G.cpre A P s ↔ ∃ m, ∀ t, G.moveOutcome A s m t → P t := by
  constructor
  · rintro ⟨m, h⟩
    exact ⟨m, fun t ⟨j, ok, eq⟩ => eq ▸ h j ok⟩
  · rintro ⟨m, h⟩
    exact ⟨m, fun j ok => h _ ⟨j, ok, rfl⟩⟩

/-- Guarded strong until. The guard holds at every proposal node and only
original states can meet the target. Taking the guard True yields reachability. -/
theorem until_iff (P T : State → Prop) (s : State) :
    G.reachUntil A P T s ↔ (arena G A).reachUntil protagonist
      (liftRegion G A P True) (liftRegion G A T False) (.original s) := by
  let B := arena G A
  let PG := liftRegion G A P True
  let TG := liftRegion G A T False
  let V := B.reachUntil protagonist PG TG
  let W := G.reachUntil A P T
  constructor
  · apply G.reachUntil_induction A P T (fun t => V (.original t))
    rintro t (hit | ⟨guard, step⟩)
    · exact (B.reachUntil_unfold protagonist PG TG _).mpr (.inl hit)
    · obtain ⟨m, all⟩ := (proposals G A _ t).mp step
      apply (B.reachUntil_unfold protagonist PG TG _).mpr
      refine .inr ⟨guard, (cpre_original G A V t).mpr ⟨m, ?_⟩⟩
      exact (B.reachUntil_unfold protagonist PG TG _).mpr
        (.inr ⟨trivial, (cpre_pending G A V t m).mpr all⟩)
  · apply B.reachUntil_induction protagonist PG TG (extend G A W)
    intro x h
    cases x with
    | original t =>
      apply (G.reachUntil_unfold A P T t).mpr
      rcases h with hit | ⟨guard, step⟩
      · exact .inl hit
      · exact .inr ⟨guard, (proposals G A W t).mpr ((cpre_original G A _ t).mp step)⟩
    | pending t m =>
      rcases h with hit | ⟨_, step⟩
      · exact False.elim hit
      · exact (cpre_pending G A _ t m).mp step

/-- The invariant permits all auxiliary states, as in p ∨ aux in AHK. -/
theorem safe_iff (P : State → Prop) (s : State) :
    G.safe A P s ↔ (arena G A).safe protagonist (liftRegion G A P True) (.original s) := by
  let B := arena G A
  let PG := liftRegion G A P True
  let V := B.safe protagonist PG
  let W := G.safe A P
  constructor
  · intro hs
    refine B.safe_of_invariant protagonist PG (extend G A W) ?_ (.original s) hs
    intro x h
    cases x with
    | original t =>
      obtain ⟨keep, step⟩ := G.safe_postfixed h
      exact ⟨keep, (cpre_original G A _ t).mpr ((proposals G A W t).mp step)⟩
    | pending t m =>
      exact ⟨trivial, (cpre_pending G A _ t m).mpr h⟩
  · apply G.safe_of_invariant A P (fun t => V (.original t))
    intro t h
    obtain ⟨keep, step⟩ := B.safe_postfixed h
    obtain ⟨m, hm⟩ := (cpre_original G A V t).mp step
    exact ⟨keep, (proposals G A _ t).mpr ⟨m, (cpre_pending G A V t m).mp (B.safe_postfixed hm).2⟩⟩

/-- Proposition 5.1, reachability with no guard on either kind of node. -/
theorem eventually_iff (T : State → Prop) (s : State) :
    G.reachUntil A (fun _ => True) T s ↔ (arena G A).reachUntil protagonist
      (fun _ => True) (liftRegion G A T False) (.original s) := by
  have eq : liftRegion G A (fun _ => True) True = (fun _ => True) := by
    funext x
    cases x <;> rfl
  simpa only [eq] using until_iff G A (fun _ => True) T s

end ATL.Game.MoveArena
