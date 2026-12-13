import ATL.Game.CoStrategy
import ATL.Game.Release

/-! GvD06 Lemma 18 and GS09 Theorem 2.33. No branching bound is used
for the perfect-recall results. A simultaneous auxiliary game lets us
apply the existing strong-until theorem to functions of proposals. -/

namespace ATL.Game
variable {Agent State : Type} (G : Game Agent State) (A : Agent → Prop)

/-- Complement of a strategic predecessor, with the same coalition. -/
theorem not_cpre_iff_dpre (Y : State → Prop) (s : State) :
    (¬ G.cpre A Y s) ↔ G.dpre A (fun t => ¬ Y t) s := by
  simp only [G.dpre_iff, Classical.not_not]

private theorem not_and_or {p q : Prop} : (¬ (p ∧ q)) ↔ ¬ p ∨ ¬ q := by
  by_cases h : p <;> simp [h]

/-- Failed safety is the least fixed point of Y ↦ ¬P ∪ D(Y). -/
theorem not_safe_least (P : State → Prop) :
    let W := fun s => ¬ G.safe A P s
    (∀ s, W s ↔ ¬ P s ∨ G.dpre A W s) ∧
    (∀ Y : State → Prop, (∀ s, ¬ P s ∨ G.dpre A Y s → Y s) → ∀ s, W s → Y s) := by
  classical
  constructor
  · intro s
    change (¬ G.safe A P s) ↔ _
    rw [G.safe_unfold, not_and_or, G.not_cpre_iff_dpre]
  · intro Y closed s lose
    apply Classical.byContradiction
    intro outside
    apply lose
    refine G.safe_of_invariant A P (fun t => ¬ Y t) ?_ s outside
    intro t ht
    refine ⟨Classical.byContradiction fun bad => ht (closed t (.inl bad)), ?_⟩
    exact Classical.byContradiction fun bad => ht (closed t (.inr ((G.dpre_iff ..).mpr bad)))

/-- Failed strong until is the greatest fixed point of
Y ↦ ¬Q ∩ (¬P ∪ D(Y)). The target test applies even at a guard failure. -/
theorem not_reachUntil_greatest (P Q : State → Prop) :
    let W := fun s => ¬ G.reachUntil A P Q s
    (∀ s, W s ↔ ¬ Q s ∧ (¬ P s ∨ G.dpre A W s)) ∧
    (∀ Y : State → Prop, (∀ s, Y s → ¬ Q s ∧ (¬ P s ∨ G.dpre A Y s)) →
      ∀ s, Y s → W s) := by
  classical
  constructor
  · intro s
    change (¬ G.reachUntil A P Q s) ↔ _
    rw [G.reachUntil_unfold, untilStep, not_or, not_and_or, G.not_cpre_iff_dpre]
  · intro Y closed s hs win
    refine G.reachUntil_induction A P Q (fun t => ¬ Y t) ?_ win hs
    intro t step ht
    obtain ⟨miss, avoid⟩ := closed t ht
    rcases step with hit | ⟨guard, force⟩
    · exact miss hit
    · exact (G.dpre_iff ..).mp (avoid.resolve_left (fun bad => bad guard)) force

/-- Player false proposes a move and player true chooses a response function.
The transition applies the latter to the former. Time and states are unchanged. -/
def responseGame : Game Bool State where
  Action s b := if b then G.CoMove A s else G.CoalitionMove A s
  actionNonempty s b := by
    cases b
    · exact ⟨fun a _ => Classical.choice (G.actionNonempty s a)⟩
    · exact ⟨fun m => ⟨_, (G.moveOutcome_nonempty A s m).choose_spec⟩⟩
  next _ j := (j true (j false)).val

/-- A strategy for the responder supplies a co-strategy in the original game. -/
def asCoStrategy (H : (G.responseGame A).Strategy (· = true)) : G.CoStrategy A :=
  fun xs s => H xs s true rfl

theorem responseOutcome_iff (s : State) (H : (G.responseGame A).Strategy (· = true))
    (u : Nat → State) :
    (G.responseGame A).Outcome (· = true) s H u ↔ G.CoOutcome A s (G.asCoStrategy A H) u := by
  constructor
  · intro h
    refine ⟨h.1, fun i => ?_⟩
    obtain ⟨j, hj, step⟩ := h.2 i
    refine ⟨j false, ?_⟩
    unfold asCoStrategy
    rw [← hj true rfl]
    exact step
  · intro h
    refine ⟨h.1, fun i => ?_⟩
    obtain ⟨m, e⟩ := h.2 i
    refine ⟨(fun b => match b with
      | false => m
      | true => H (past u i) (u i) true rfl), ?_, e⟩
    rintro _ rfl
    rfl

theorem response_cpre_iff (Y : State → Prop) (s : State) :
    (G.responseGame A).cpre (· = true) Y s ↔ G.dpre A Y s := by
  constructor
  · rintro ⟨r, hr⟩
    refine ⟨r true rfl, fun m => hr (fun b => match b with
      | false => m
      | true => r true rfl) ?_⟩
    rintro _ rfl
    rfl
  · rintro ⟨r, hr⟩
    refine ⟨fun b hb => by subst b; exact r, fun j hj => ?_⟩
    change Y ((j true) (j false)).val
    rw [hj true rfl]
    exact hr (j false)

/-- No finite deadline is assumed. The least region embeds into the reachability
region of the response game by the latter's fixed-point equation. -/
theorem response_reach_of_not_safe (P : State → Prop) {s : State} (h : ¬ G.safe A P s) :
    (G.responseGame A).reachUntil (· = true) (fun _ => True) (fun t => ¬ P t) s := by
  apply (G.not_safe_least A P).2 _ _ s h
  intro t step
  rw [reachUntil_unfold]
  exact step.imp_right fun d => ⟨trivial, (G.response_cpre_iff A _ t).mpr d⟩

theorem not_safe_iff_coStrategy (P : State → Prop) (s : State) :
    (¬ G.safe A P s) ↔ ∃ R : G.CoStrategy A,
      ∀ u, G.CoOutcome A s R u → ∃ i, ¬ P (u i) := by
  constructor
  · intro h
    obtain ⟨H, win⟩ := G.response_reach_of_not_safe A P h
    refine ⟨G.asCoStrategy A H, fun u hu => ?_⟩
    obtain ⟨i, bad, _⟩ := win u ((G.responseOutcome_iff ..).mpr hu)
    exact ⟨i, bad⟩
  · rintro ⟨R, block⟩ ⟨F, win⟩
    obtain ⟨out, co⟩ := G.coPlay_outcomes A s F R
    obtain ⟨i, bad⟩ := block _ co
    exact bad (win _ out i)

/-- A single positional response works from the entire region where
strong until fails, even with infinitely many distinct successors. -/
theorem not_reachUntil_positional (P Q : State → Prop) :
    ∃ r : G.PositionalCoStrategy A, ∀ s, ¬ G.reachUntil A P Q s →
      ∀ u, G.CoOutcome A s (fun _ => r) u →
        ∀ i, Q (u i) → ∃ j < i, ¬ P (u j) := by
  let W := fun s => ¬ G.reachUntil A P Q s
  have closed (t : State) (h : W t) :
      ¬ Q t ∧ (¬ P t ∨ (G.responseGame A).cpre (· = true) W t) := by
    rw [G.response_cpre_iff]
    exact ((G.not_reachUntil_greatest A P Q).1 t).mp h
  obtain ⟨r, wins⟩ := (G.responseGame A).release_positional_of_postfixed (· = true)
    (fun t => ¬ P t) (fun t => ¬ Q t) W closed
  refine ⟨fun t => r t true rfl, fun s hs u hu i hit => ?_⟩
  have rel := wins s hs u ((G.responseOutcome_iff A s (fun _ => r) u).mpr hu)
  exact Classical.byContradiction fun none => rel i (fun j hj bad => none ⟨j, hj, bad⟩) hit

/-- At each occurrence of Q the guard must already have failed strictly
earlier. In particular there can be no counterplay when Q holds initially. -/
theorem not_reachUntil_iff_coStrategy (P Q : State → Prop) (s : State) :
    (¬ G.reachUntil A P Q s) ↔ ∃ R : G.CoStrategy A,
      ∀ u, G.CoOutcome A s R u → ∀ i, Q (u i) → ∃ j < i, ¬ P (u j) := by
  constructor
  · intro h
    obtain ⟨r, win⟩ := G.not_reachUntil_positional A P Q
    exact ⟨fun _ => r, win s h⟩
  · rintro ⟨R, block⟩ ⟨F, win⟩
    obtain ⟨out, co⟩ := G.coPlay_outcomes A s F R
    obtain ⟨i, hit, earlier⟩ := win _ out
    obtain ⟨j, hj, bad⟩ := block _ co i hit
    exact bad (earlier j hj)

/-- Convert an entire guarantee, independently of its path objective. -/
theorem coStrategy_iff_completion (s : State) (W : (Nat → State) → Prop) :
    (∃ R : G.CoStrategy A, ∀ u, G.CoOutcome A s R u → W u) ↔
      ∃ H : G.CompletionStrategy A, ∀ u, G.CompletionOutcome A s H u → W u := by
  constructor
  · rintro ⟨R, h⟩
    exact ⟨G.liftStrategy A R, fun u hu => h u ((G.liftStrategy_outcome_iff ..).mp hu)⟩
  · rintro ⟨H, h⟩
    exact ⟨G.projectStrategy A H, h⟩

end ATL.Game

namespace ATL.Model
variable {Agent State Atom : Type} (M : Model Agent State Atom) (A : Agent → Prop)

/-- GS09 Theorem 2.33(1), with a complete profile for each proposal. -/
theorem not_satisfies_next_iff_completion (f : Formula Agent Atom) (s : State) :
    (¬ M.Satisfies (.next A f) s) ↔ ∃ c : M.CompletionMove A s,
      ∀ m, ¬ M.Satisfies f (M.next s (c m).val) := by
  rw [M.satisfies_next_iff_cpre, M.not_cpre_iff_dpre]
  constructor
  · rintro ⟨r, hr⟩
    refine ⟨M.liftMove A s r, ?_⟩
    change ∀ m, ¬ M.Satisfies f (M.projectMove A s (M.liftMove A s r) m).val
    rwa [M.project_liftMove]
  · rintro ⟨c, hc⟩
    exact ⟨M.projectMove A s c, hc⟩

/-- GS09 Theorem 2.33(2). The violating time may depend on the play. -/
theorem not_satisfies_always_iff_completion (f : Formula Agent Atom) (s : State) :
    (¬ M.Satisfies (.always A f) s) ↔ ∃ H : M.CompletionStrategy A,
      ∀ u, M.CompletionOutcome A s H u → ∃ i, ¬ M.Satisfies f (u i) :=
  (M.not_safe_iff_coStrategy A (M.Satisfies f) s).trans (M.coStrategy_iff_completion ..)

/-- GS09 Theorem 2.33(3), with the original strong-until endpoint. -/
theorem not_satisfies_until_iff_completion (f g : Formula Agent Atom) (s : State) :
    (¬ M.Satisfies (.until A f g) s) ↔ ∃ H : M.CompletionStrategy A,
      ∀ u, M.CompletionOutcome A s H u →
        ∀ i, M.Satisfies g (u i) → ∃ j < i, ¬ M.Satisfies f (u j) :=
  (M.not_reachUntil_iff_coStrategy A (M.Satisfies f) (M.Satisfies g) s).trans
    (M.coStrategy_iff_completion ..)

end ATL.Model
