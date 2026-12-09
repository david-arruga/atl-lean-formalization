import ATL.Game.Always
import ATL.Game.Until

/-!
The universal modality ⟨⟨∅⟩⟩G quantifies over the states reachable by finitely
many legal joint moves. This lets us localize the extremal fixed-point
principles of Goranko and van Drimmelen to the states accessible from a root.
-/
namespace ATL.Game

variable {Agent State : Type} (G : ATL.Game Agent State)

/-- Reachability by zero or more legal joint moves from a designated state. -/
inductive Reachable (root : State) : State → Prop where
  | refl : Reachable root root
  | step {v : State} (h : Reachable root v) (j : (a : Agent) → G.Action v a) :
      Reachable root (G.next v j)

/-- Empty-coalition safety at the root means P holds at every reachable state. -/
theorem safe_empty_iff_reachable (P : State → Prop) (s : State) :
    G.safe (fun _ => False) P s ↔ ∀ t, G.Reachable s t → P t := by
  constructor
  · intro hs t ht
    have stays : G.safe (fun _ => False) P t := by
      induction ht with
      | refl => exact hs
      | step _ j ih => exact (G.cpre_empty_iff ..).mp (G.safe_postfixed ih).2 j
    exact (G.safe_postfixed stays).1
  · intro all
    apply G.safe_of_invariant _ P (G.Reachable s) _ s .refl
    intro t ht
    exact ⟨all t ht, (G.cpre_empty_iff ..).mpr (fun j => ht.step j)⟩

/-- A safety invariant only needs to be post-fixed within the reachable region. -/
theorem safe_of_reachable_invariant (s : State) (C : Agent → Prop) (P I : State → Prop)
    (localStep : ∀ t, G.Reachable s t → I t → P t ∧ G.cpre C I t) :
    ∀ t, G.Reachable s t → I t → G.safe C P t := by
  let region (t : State) := G.Reachable s t ∧ I t
  have invariant (t : State) (h : region t) : P t ∧ G.cpre C region t := by
    obtain ⟨hp, m, hm⟩ := localStep t h.1 h.2
    exact ⟨hp, m, fun j hj => ⟨h.1.step j, hm j hj⟩⟩
  exact fun t ht hi => G.safe_of_invariant C P region invariant t ⟨ht, hi⟩

/-- A pre-fixed region for until only needs to satisfy the induction premise
on states reachable from the root. -/
theorem reachUntil_induction_reachable (s : State) (C : Agent → Prop) (P T Y : State → Prop)
    (localStep : ∀ t, G.Reachable s t → G.untilStep C P T Y t → Y t) :
    ∀ t, G.Reachable s t → G.reachUntil C P T t → Y t := by
  let region (t : State) := G.Reachable s t → Y t
  have closed (t : State) (h : G.untilStep C P T region t) : region t := by
    intro ht
    apply localStep t ht
    obtain target | ⟨guard, m, hm⟩ := h
    · exact Or.inl target
    · exact Or.inr ⟨guard, m, fun j hj => hm j hj (ht.step j)⟩
  exact fun _ ht hw => G.reachUntil_induction C P T region closed hw ht

end ATL.Game

namespace ATL.Model

/-- The state-formula version of the reachability characterization of ⟨⟨∅⟩⟩G. -/
theorem satisfies_empty_always_iff_reachable {Agent State Atom : Type}
    (M : ATL.Model Agent State Atom) (φ : ATL.Formula Agent Atom) (s : State) :
    M.Satisfies (.always (fun _ => False) φ) s ↔ ∀ t, M.Reachable s t → M.Satisfies φ t :=
  M.safe_empty_iff_reachable (M.Satisfies φ) s

end ATL.Model
