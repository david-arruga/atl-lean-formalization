import ATL.Game.CoStrategyDuality
import ATL.Model.HennessyMilner
import ATL.Model.Positional

/-! Local finite deadlines for image-finite games. Each state has finitely
many distinct successors. The set of states and the menus can be infinite. -/
namespace ATL.Game
variable {Agent State : Type} (G : Game Agent State)

private theorem list_stage (Y : Nat → State → Prop)
    (mono : ∀ i t, Y i t → Y (i+1) t) (xs : List State) :
    ∃ n, ∀ t ∈ xs, (∃ i, Y i t) → Y n t := by
  have grow {i j : Nat} {t} (h : i ≤ j) (hi : Y i t) : Y j t := by
    induction h with
    | refl => exact hi
    | step _ ih => exact mono _ _ ih
  induction xs with
  | nil => exact ⟨0, by simp⟩
  | cons x xs ih =>
    obtain ⟨n, bound⟩ := ih
    by_cases hit : ∃ i, Y i x
    · obtain ⟨i, hi⟩ := hit
      refine ⟨max i n, fun t mem ht => ?_⟩
      rcases List.mem_cons.mp mem with rfl | tail
      · exact grow (Nat.le_max_left ..) hi
      · exact grow (Nat.le_max_right ..) (bound _ tail ht)
    · refine ⟨n, fun t mem ht => ?_⟩
      rcases List.mem_cons.mp mem with rfl | tail
      · exact (hit ht).elim
      · exact bound _ tail ht

/-- At each state an increasing union agrees with one stage on all successors,
so both the ordinary and dual predecessors see that same stage. -/
theorem predecessor_stage (finite : G.ImageFinite) (Y : Nat → State → Prop)
    (mono : ∀ i t, Y i t → Y (i+1) t) (s : State) :
    ∃ n, ∀ A, (G.cpre A (fun t => ∃ i, Y i t) s ↔ G.cpre A (Y n) s) ∧
      (G.dpre A (fun t => ∃ i, Y i t) s ↔ G.dpre A (Y n) s) := by
  obtain ⟨xs, covers⟩ := finite s
  obtain ⟨n, bound⟩ := list_stage Y mono xs
  have same (j) : (∃ i, Y i (G.next s j)) ↔ Y n (G.next s j) :=
    ⟨bound _ (covers j), fun h => ⟨n, h⟩⟩
  refine ⟨n, fun A => ⟨G.cpre_congr_successors A s same, ?_⟩⟩
  rw [G.dpre_iff, G.dpre_iff]
  exact not_congr (G.cpre_congr_successors A s fun j => not_congr (same j))

/-- The union of the finite layers is closed. The least-region induction
principle gives the forward direction without any global state bound. -/
theorem reachUntil_iff_exists_layer (finite : G.ImageFinite)
    (A : Agent → Prop) (P T : State → Prop) (s : State) :
    G.reachUntil A P T s ↔ ∃ n, G.untilLayer A P T n s := by
  constructor
  · apply G.reachUntil_induction
    intro t step
    rcases step with hit | ⟨guard, force⟩
    · exact ⟨0, hit⟩
    obtain ⟨n, stage⟩ := G.predecessor_stage finite _ (G.untilLayer_succ A P T) t
    exact ⟨n+1, Or.inr ⟨guard, (stage A).1.mp force⟩⟩
  · rintro ⟨n, layer⟩
    obtain ⟨move, win⟩ := G.untilLayer_positional A P T
    refine ⟨fun _ => move, fun u hu => ?_⟩
    obtain ⟨i, _, hit⟩ := win n s layer u hu
    exact ⟨i, hit⟩

/-- Every transition of the response game is a transition of the source. -/
theorem responseGame_imageFinite (finite : G.ImageFinite) (A : Agent → Prop) :
    (G.responseGame A).ImageFinite := by
  intro s
  obtain ⟨xs, covers⟩ := finite s
  refine ⟨xs, fun j => ?_⟩
  obtain ⟨profile, _, step⟩ := ((j true) (j false)).property
  change ((j true) (j false)).val ∈ xs
  rw [← step]
  exact covers profile

/-- A fixed state-based response rule works at every losing safety state.
The bound n is chosen after s and before the path. -/
theorem not_safe_positional (finite : G.ImageFinite) (A : Agent → Prop) (P : State → Prop) :
    ∃ r : G.PositionalCoStrategy A, ∀ s, ¬ G.safe A P s → ∃ n, ∀ u,
      G.CoOutcome A s (fun _ => r) u → ∃ i ≤ n, ¬ P (u i) := by
  let D := G.responseGame A
  obtain ⟨r, win⟩ := D.untilLayer_positional (· = true) (fun _ => True) (fun t => ¬ P t)
  refine ⟨fun t => r t true rfl, fun s hs => ?_⟩
  obtain ⟨n, layer⟩ := (D.reachUntil_iff_exists_layer
    (G.responseGame_imageFinite finite A) _ _ _ s).mp (G.response_reach_of_not_safe A P hs)
  refine ⟨n, fun u hu => ?_⟩
  obtain ⟨i, le, bad, _⟩ := win n s layer u ((G.responseOutcome_iff A s (fun _ => r) u).mpr hu)
  exact ⟨i, le, bad⟩

end ATL.Game

namespace ATL.Model
variable {Agent State Atom : Type} (M : Model Agent State Atom)

/-- Positional and state-history readings agree for nested classical ATL
on image-finite games, including games with infinitely many states. -/
theorem satisfiesPositional_eq_of_imageFinite (finite : M.ImageFinite)
    (f : Formula Agent Atom) : M.SatisfiesPositional f = M.Satisfies f := by
  apply M.satisfiesPositional_eq_of_until _ f
  intro A P T s
  refine ⟨M.enforces_of_positional, fun win => ?_⟩
  obtain ⟨n, layer⟩ := (M.reachUntil_iff_exists_layer finite A P T s).mp win
  obtain ⟨move, wins⟩ := M.untilLayer_positional A P T
  refine ⟨move, fun path out => ?_⟩
  obtain ⟨i, _, hit⟩ := wins n s layer path out
  exact ⟨i, hit⟩

/-- GS09 Remark 2.34 for negated G. Lift the same state response at
each visit, so the resulting profile-valued policy is positional too. -/
theorem not_always_iff_positional_completion (finite : M.ImageFinite)
    (A : Agent → Prop) (f : Formula Agent Atom) (s : State) :
    (¬ M.Satisfies (.always A f) s) ↔ ∃ c : (t : State) → M.CompletionMove A t,
      ∀ u, M.CompletionOutcome A s (fun _ => c) u → ∃ i, ¬ M.Satisfies f (u i) := by
  constructor
  · intro h
    obtain ⟨r, allStates⟩ := M.not_safe_positional finite A (M.Satisfies f)
    obtain ⟨_, win⟩ := allStates s h
    refine ⟨fun t => M.liftMove A t (r t), fun u hu => ?_⟩
    obtain ⟨i, _, bad⟩ := win u ((M.liftStrategy_outcome_iff A s (fun _ => r) u).mp hu)
    exact ⟨i, bad⟩
  · rintro ⟨c, win⟩
    exact (M.not_satisfies_always_iff_completion ..).mpr ⟨fun _ => c, win⟩

/-- GS09 Remark 2.34 for negated U. No finiteness hypothesis is required. -/
theorem not_until_iff_positional_completion (A : Agent → Prop) (f g : Formula Agent Atom)
    (s : State) :
    (¬ M.Satisfies (.until A f g) s) ↔ ∃ c : (t : State) → M.CompletionMove A t,
      ∀ u, M.CompletionOutcome A s (fun _ => c) u →
        ∀ i, M.Satisfies g (u i) → ∃ j < i, ¬ M.Satisfies f (u j) := by
  constructor
  · intro h
    obtain ⟨r, win⟩ := M.not_reachUntil_positional A (M.Satisfies f) (M.Satisfies g)
    exact ⟨fun t => M.liftMove A t (r t), fun u hu =>
      win s h u ((M.liftStrategy_outcome_iff A s (fun _ => r) u).mp hu)⟩
  · rintro ⟨c, win⟩
    exact (M.not_satisfies_until_iff_completion ..).mpr ⟨fun _ => c, win⟩

end ATL.Model
