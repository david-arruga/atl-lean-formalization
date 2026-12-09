/-!
Concurrent games with state-dependent legal actions. For the finite game of
Alur, Henzinger and Kupferman (2002), §2.1, take the published state and agent
sets and the corresponding finite legal moves. No finiteness hypothesis is
needed for the first-step results below.
-/
namespace ATL

/-- A deterministic concurrent game. An evaluation state is supplied separately. -/
structure Game (Agent State : Type) where
  Action : State → Agent → Type
  actionNonempty : ∀ s a, Nonempty (Action s a)
  next : (s : State) → ((a : Agent) → Action s a) → State

namespace Game

variable {Agent State : Type} (G : Game Agent State)

/-- Actions selected simultaneously by every member of the coalition. -/
abbrev CoalitionMove (C : Agent → Prop) (s : State) :=
  (a : Agent) → C a → G.Action s a

/-- A joint action completes a coalition move when they agree on every member. -/
def Compatible (C : Agent → Prop) (s : State) (m : G.CoalitionMove C s)
    (j : (a : Agent) → G.Action s a) : Prop :=
  ∀ a (ha : C a), j a = m a ha

/-- A state is a possible successor when some compatible joint move reaches it.
See Alur, Henzinger and Kupferman (2002), §§2.1 and 3.2. -/
def moveOutcome (C : Agent → Prop) (s : State) (m : G.CoalitionMove C s)
    (t : State) : Prop :=
  ∃ j, G.Compatible C s m j ∧ G.next s j = t

/-- Fill the other agents' actions while keeping all choices of the coalition. -/
theorem exists_completion (C : Agent → Prop) (s : State) (m : G.CoalitionMove C s) :
    ∃ j, G.Compatible C s m j := by
  classical
  refine ⟨fun a => if ha : C a then m a ha else Classical.choice (G.actionNonempty s a), ?_⟩
  intro a ha
  simp [ha]

/-- Every legal coalition move has at least one successor. -/
theorem moveOutcome_nonempty (C : Agent → Prop) (s : State) (m : G.CoalitionMove C s) :
    ∃ t, G.moveOutcome C s m t := by
  obtain ⟨j, hj⟩ := G.exists_completion C s m
  exact ⟨G.next s j, j, hj, rfl⟩

/-- States from which the coalition can force its next state to satisfy a target. -/
def cpre (C : Agent → Prop) (target : State → Prop) (s : State) : Prop :=
  ∃ m : G.CoalitionMove C s, ∀ j, G.Compatible C s m j → target (G.next s j)

/-- With no members, the coalition can guarantee precisely the targets satisfied
by the successors of every joint action. -/
theorem cpre_empty_iff (P : State → Prop) (s : State) :
    G.cpre (fun _ => False) P s ↔ ∀ j, P (G.next s j) := by
  constructor
  · rintro ⟨_, hm⟩ j
    exact hm j (fun _ ha => ha.elim)
  · intro h
    exact ⟨fun _ ha => ha.elim, fun j _ => h j⟩

/-- With every agent in the coalition, a joint action suffices to force its
single successor. -/
theorem cpre_all_iff (P : State → Prop) (s : State) :
    G.cpre (fun _ => True) P s ↔ ∃ j, P (G.next s j) := by
  constructor
  · rintro ⟨m, hm⟩
    exact ⟨fun a => m a trivial, hm _ (fun _ _ => rfl)⟩
  · rintro ⟨j, hj⟩
    refine ⟨fun a _ => j a, ?_⟩
    intro k hk
    have heq : k = j := funext (fun a => hk a trivial)
    exact heq.symm ▸ hj

/-- Broadening the target preserves a coalition's ability to force it. -/
theorem cpre_mono (C : Agent → Prop) {P Q : State → Prop}
    (h : ∀ t, P t → Q t) {s : State} (hs : G.cpre C P s) : G.cpre C Q s := by
  obtain ⟨m, hm⟩ := hs
  exact ⟨m, fun j hj => h _ (hm j hj)⟩

/-- One-step ability depends only on the target at actual successors. -/
theorem cpre_congr_successors (C : Agent → Prop) (s : State) {P Q : State → Prop}
    (h : ∀ j, P (G.next s j) ↔ Q (G.next s j)) : G.cpre C P s ↔ G.cpre C Q s := by
  constructor
  · intro hs
    obtain ⟨m, hm⟩ := hs
    exact ⟨m, fun j hj => (h j).mp (hm j hj)⟩
  · intro hs
    obtain ⟨m, hm⟩ := hs
    exact ⟨m, fun j hj => (h j).mpr (hm j hj)⟩

end Game
end ATL
