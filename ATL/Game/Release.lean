import ATL.Game.TurnBased

/-! Release as a path objective on concurrent games. The classical ATL
grammar stays the one of AHK. Only the strategic converse uses turn-based
control; the inclusive endpoint convention already holds on a single path. -/
namespace ATL.Game
variable {Agent State : Type} (G : Game Agent State)

/-- P releases Q: Q is required at every time with no *earlier* P. -/
def ReleaseOn (P Q : State → Prop) (path : Nat → State) :=
  ∀ i, (∀ j < i, ¬ P (path j)) → Q (path i)

theorem releaseOn_iff_through_first {P Q : State → Prop} {path : Nat → State} {n : Nat}
    (first : P (path n)) (before : ∀ j < n, ¬ P (path j)) :
    ReleaseOn P Q path ↔ ∀ i ≤ n, Q (path i) := by
  constructor
  · exact fun h i hi => h i (fun j hj => before j (by omega))
  · intro h i earlier
    by_cases hi : i ≤ n
    · exact h i hi
    · exact (earlier n (by omega) first).elim

theorem releaseOn_iff_always_of_never {P Q : State → Prop} {path : Nat → State}
    (never : ∀ i, ¬ P (path i)) : ReleaseOn P Q path ↔ ∀ i, Q (path i) :=
  ⟨fun h i => h i (fun j _ => never j), fun h i _ => h i⟩

theorem not_untilOn_iff_releaseOn (P Q : State → Prop) (path : Nat → State) :
    (¬ ∃ i, Q (path i) ∧ ∀ j < i, P (path j)) ↔
      ReleaseOn (fun s => ¬ P s) (fun s => ¬ Q s) path := by
  classical
  simp only [ReleaseOn, Classical.not_not]
  constructor
  · exact fun none i earlier hit => none ⟨i, hit, earlier⟩
  · rintro block ⟨i, hit, earlier⟩
    exact block i earlier hit

/-- Enforce the release objective along every outcome of one strategy. -/
def release (C : Agent → Prop) (P Q : State → Prop) (s : State) :=
  ∃ F : G.Strategy C, ∀ path, G.Outcome C s F path → ReleaseOn P Q path

theorem release_postfixed {C : Agent → Prop} {P Q : State → Prop} {s : State}
    (win : G.release C P Q s) : Q s ∧ (P s ∨ G.cpre C (G.release C P Q) s) := by
  obtain ⟨F, wins⟩ := win
  obtain ⟨path, out⟩ := G.outcome_nonempty C s F
  refine ⟨out.1 ▸ wins path out 0 (by simp), ?_⟩
  by_cases hit : P s
  · exact .inl hit
  apply Or.inr
  refine ⟨F [] s, fun j compatible => ⟨fun xs => F (s :: xs), ?_⟩⟩
  intro tail follows i earlier
  apply wins _ (G.outcome_prepend F ⟨j, compatible, rfl⟩ follows) (i+1)
  intro k hk
  cases k with
  | zero => exact hit
  | succ k => exact earlier k (by omega)

/-- A single positional strategy works on the whole post-fixed region. -/
theorem release_positional_of_postfixed (C : Agent → Prop) (P Q I : State → Prop)
    (closed : ∀ s, I s → Q s ∧ (P s ∨ G.cpre C I s)) :
    ∃ move : G.PositionalStrategy C, ∀ s, I s → ∀ path,
      G.Outcome C s (fun _ => move) path → ReleaseOn P Q path := by
  classical
  let move (s : State) : G.CoalitionMove C s := if h : G.cpre C I s then h.choose
    else fun a _ => Classical.choice (G.actionNonempty s a)
  refine ⟨move, fun s start path out i noEarlier => ?_⟩
  apply (closed _ _).1
  induction i with
  | zero => exact out.1.symm ▸ start
  | succ i ih =>
    have active := ih (fun j hj => noEarlier j (by omega))
    have cont := (closed _ active).2.resolve_left (noEarlier i (by omega))
    obtain ⟨j, agree, step⟩ := out.2 i
    exact step ▸ cont.choose_spec j (by simpa only [move, dif_pos cont] using agree)

theorem release_of_postfixed (C : Agent → Prop) (P Q I : State → Prop)
    (closed : ∀ s, I s → Q s ∧ (P s ∨ G.cpre C I s)) (s : State) (start : I s) :
    G.release C P Q s := by
  obtain ⟨move, wins⟩ := G.release_positional_of_postfixed C P Q I closed
  exact ⟨fun _ => move, wins s start⟩

theorem release_unfold (C : Agent → Prop) (P Q : State → Prop) (s : State) :
    G.release C P Q s ↔ Q s ∧ (P s ∨ G.cpre C (G.release C P Q) s) := by
  refine ⟨G.release_postfixed, ?_⟩
  let I u := Q u ∧ (P u ∨ G.cpre C (G.release C P Q) u)
  apply G.release_of_postfixed C P Q I _ s
  exact fun _ h => ⟨h.1, h.2.imp_right (G.cpre_mono C (fun _ => G.release_postfixed))⟩

/-- Opposite path objectives cannot both be enforced, even with simultaneous moves. -/
theorem not_until_of_complement_release (C : Agent → Prop) (P Q : State → Prop) (s : State)
    (block : G.release (fun a => ¬ C a) (fun u => ¬ P u) (fun u => ¬ Q u) s) :
    ¬ G.reachUntil C P Q s := by
  let I := G.release (fun a => ¬ C a) (fun u => ¬ P u) (fun u => ¬ Q u)
  intro win
  apply G.reachUntil_induction C P Q (fun u => ¬ I u) _ win block
  rintro u (goal | ⟨guard, step⟩) keep
  · exact (G.release_postfixed keep).1 goal
  · have cont := (G.release_postfixed keep).2.resolve_left (fun no => no guard)
    exact G.cpre_regular step (G.cpre_mono _ (fun _ hi no => no hi) cont)

/-- The complementary coalition can enforce the path dual of any failed
strong-until objective on a turn-based synchronous game. -/
theorem TurnBased.not_until_iff_release_complement {G : Game Agent State} (turns : G.TurnBased)
    (C : Agent → Prop) (P Q : State → Prop) (s : State) :
    (¬ G.reachUntil C P Q s) ↔ G.release (fun a => ¬ C a) (fun u => ¬ P u) (fun u => ¬ Q u) s := by
  refine ⟨?_, G.not_until_of_complement_release C P Q s⟩
  let W := G.reachUntil C P Q
  apply G.release_of_postfixed _ _ _ (fun u => ¬ W u) _ s
  intro u outside
  have closed := (G.reachUntil_unfold C P Q u).mpr
  refine ⟨fun goal => outside (closed (.inl goal)), ?_⟩
  by_cases guard : P u
  · obtain ⟨_, ctrl⟩ := turns.exists_controller u
    exact .inr ((ctrl.cpre_duality C W).mp (fun step => outside (closed (.inr ⟨guard, step⟩))))
  · exact .inl guard

end ATL.Game

namespace ATL.Model
variable {Agent State Atom : Type} (M : Model Agent State Atom)

/-- On turn-based games strategic release has a translation back into
the original ATL grammar, with the complementary coalition under negation. -/
theorem turnBased_release_iff_satisfies (turns : M.TurnBased) (C : Agent → Prop)
    (f g : Formula Agent Atom) (s : State) :
    M.release C (M.Satisfies f) (M.Satisfies g) s ↔
      M.Satisfies (.neg (.until (fun a => ¬ C a) f.neg g.neg)) s := by
  classical
  have law := (turns.not_until_iff_release_complement (fun a => ¬ C a)
    (fun u => ¬ M.Satisfies f u) (fun u => ¬ M.Satisfies g u) s).symm
  change _ ↔ ¬ M.reachUntil (fun a => ¬ C a) (fun u => ¬ M.Satisfies f u) (fun u => ¬ M.Satisfies g u) s
  simpa only [Classical.not_not] using law

end ATL.Model
