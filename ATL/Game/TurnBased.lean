import ATL.Game.Coalition
import ATL.Game.Always
import ATL.Game.Until

/-! AHK (2002), §2.1.1. Nonmoving agents have one legal action each.
One-step determinacy also holds if they have redundant actions whose
choices cannot affect the successor. -/
namespace ATL.Game
variable {Agent State : Type} (G : Game Agent State)

/-- The synchronous turn-based condition in the legal-action presentation.
Legal action types are already required to be nonempty by Game. -/
def TurnBased : Prop :=
  ∀ s, ∃ owner : Agent, ∀ b, b ≠ owner → Subsingleton (G.Action s b)

/-- Changing the other players' choices cannot change this transition. -/
def Controls (s : State) (owner : Agent) : Prop :=
  ∀ j k : (a : Agent) → G.Action s a, j owner = k owner → G.next s j = G.next s k

theorem controls_of_singleton_others {s : State} {owner : Agent}
    (other : ∀ b, b ≠ owner → Subsingleton (G.Action s b)) : G.Controls s owner := by
  intro j k agree
  apply congrArg (G.next s)
  funext b
  by_cases eq : b = owner
  · exact eq ▸ agree
  · exact (other b eq).allEq ..

theorem TurnBased.exists_controller {G : Game Agent State} (turns : G.TurnBased) (s : State) :
    ∃ a, G.Controls s a := by
  obtain ⟨a, ha⟩ := turns s
  exact ⟨a, G.controls_of_singleton_others ha⟩

namespace Controls
variable {G : Game Agent State} {s : State} {owner : Agent}

theorem cpre_of_member (control : G.Controls s owner) {C : Agent → Prop} (member : C owner)
    (P : State → Prop) : G.cpre C P s ↔ ∃ j, P (G.next s j) := by
  constructor
  · rintro ⟨m, force⟩
    obtain ⟨j, hj⟩ := G.exists_completion C s m
    exact ⟨j, force j hj⟩
  · rintro ⟨j, good⟩
    exact ⟨fun a _ => j a, fun k agree => control k j (agree owner member) ▸ good⟩

theorem cpre_of_nonmember (control : G.Controls s owner) {C : Agent → Prop} (outside : ¬ C owner)
    (P : State → Prop) : G.cpre C P s ↔ ∀ j, P (G.next s j) := by
  classical
  constructor
  · rintro ⟨m, force⟩ j
    let k (a : Agent) : G.Action s a := if h : C a then m a h else j a
    have same := control k j (by simp [k, outside])
    exact same ▸ force k (fun a ha => by simp [k, ha])
  · intro every
    exact ⟨fun a _ => Classical.choice (G.actionNonempty s a), fun j _ => every j⟩

theorem cpre_duality (control : G.Controls s owner) (C : Agent → Prop) (P : State → Prop) :
    (¬ G.cpre C P s) ↔ G.cpre (fun a => ¬ C a) (fun u => ¬ P u) s := by
  classical
  by_cases h : C owner
  · rw [control.cpre_of_member h, control.cpre_of_nonmember (C := fun a => ¬ C a) (fun no => no h)]
    simp
  · rw [control.cpre_of_nonmember h, control.cpre_of_member (C := fun a => ¬ C a) h]
    simp

end Controls

/-- On a turn-based game, failure to force eventual P is equivalent to
the complementary coalition's ability to keep P false forever. -/
theorem TurnBased.not_reach_iff_safe_complement {G : Game Agent State} (turns : G.TurnBased)
    (C : Agent → Prop) (P : State → Prop) (s : State) :
    (¬ G.reachUntil C (fun _ => True) P s) ↔ G.safe (fun a => ¬ C a) (fun u => ¬ P u) s := by
  let W := G.reachUntil C (fun _ => True) P
  let B := fun a => ¬ C a
  constructor
  · apply G.safe_of_invariant B (fun u => ¬ P u) (fun u => ¬ W u)
    intro u outside
    have closed := (G.reachUntil_unfold C (fun _ => True) P u).mpr
    obtain ⟨a, ctrl⟩ := turns.exists_controller u
    exact ⟨fun hit => outside (closed (.inl hit)), (ctrl.cpre_duality C W).mp
      (fun step => outside (closed (.inr ⟨trivial, step⟩)))⟩
  · intro safe win
    let I := G.safe B (fun u => ¬ P u)
    apply G.reachUntil_induction C (fun _ => True) P (fun u => ¬ I u) _ win safe
    rintro u (hit | ⟨_, step⟩) keep
    · exact (G.safe_postfixed keep).1 hit
    · obtain ⟨_, block⟩ := G.safe_postfixed keep
      exact G.cpre_regular step (G.cpre_mono B (fun _ hi no => no hi) block)

end ATL.Game

namespace ATL.Model
variable {Agent State Atom : Type} (M : Model Agent State Atom)

theorem turnBased_next_duality (turns : M.TurnBased) (C : Agent → Prop) (f : Formula Agent Atom)
    (s : State) : (¬ M.Satisfies (.next C f) s) ↔ M.Satisfies (.next (fun a => ¬ C a) f.neg) s := by
  rw [M.satisfies_next_iff_cpre, M.satisfies_next_iff_cpre]
  obtain ⟨_, ctrl⟩ := turns.exists_controller s
  exact ctrl.cpre_duality C (M.Satisfies f)

end ATL.Model
