import ATL.Game.Always
import ATL.Game.Until

/-! A CGS version of the move condition for a fixed coalition (AHKV98,
pp. 13–16). Formula polarity determines which direction of matching is used. -/
namespace ATL.Game
variable {Agent S T : Type}

def MatchesFor (G : Game Agent S) (H : Game Agent T) (R : S → T → Prop)
    (C : Agent → Prop) : Prop :=
  ∀ ⦃s t⦄, R s t → ∀ m : G.CoalitionMove C s, ∃ k : H.CoalitionMove C t,
    ∀ t', H.moveOutcome C t k t' → ∃ s', G.moveOutcome C s m s' ∧ R s' t'

namespace MatchesFor
variable {G : Game Agent S} {H : Game Agent T} {R : S → T → Prop}

theorem cpre {C : Agent → Prop} (step : G.MatchesFor H R C) {P : S → Prop} {Q : T → Prop}
    (lift : ∀ ⦃s t⦄, R s t → P s → Q t) {s t} (rel : R s t) (win : G.cpre C P s) :
    H.cpre C Q t := by
  obtain ⟨m, force⟩ := win
  obtain ⟨k, matchSucc⟩ := step rel m
  refine ⟨k, fun j hj => ?_⟩
  obtain ⟨_, ⟨i, hi, rfl⟩, related⟩ := matchSucc _ ⟨j, hj, rfl⟩
  exact lift related (force i hi)

/-- The relational image of the source safety region is a target invariant. -/
theorem safe {C : Agent → Prop} (step : G.MatchesFor H R C) {P : S → Prop} {Q : T → Prop}
    (lift : ∀ ⦃s t⦄, R s t → P s → Q t) {s t} (rel : R s t) (win : G.safe C P s) :
    H.safe C Q t := by
  let I t := ∃ s, R s t ∧ G.safe C P s
  apply H.safe_of_invariant C Q I _ t ⟨s, rel, win⟩
  rintro _ ⟨u, related, safeAt⟩
  obtain ⟨holds, keep⟩ := G.safe_postfixed safeAt
  exact ⟨lift related holds, step.cpre (Q := I) (fun {_ _} hr hs => ⟨_, hr, hs⟩) related keep⟩

/-- Until induction uses all related target states at a source state.
It requires neither finite branching nor a common deadline for all paths. -/
theorem reachUntil {C : Agent → Prop} (step : G.MatchesFor H R C)
    {P A : S → Prop} {Q B : T → Prop}
    (guard : ∀ ⦃s t⦄, R s t → P s → Q t) (goal : ∀ ⦃s t⦄, R s t → A s → B t)
    {s t} (rel : R s t) (win : G.reachUntil C P A s) : H.reachUntil C Q B t := by
  let Y s := ∀ t, R s t → H.reachUntil C Q B t
  have closed (u : S) (h : G.untilStep C P A Y u) : Y u := by
    intro v related
    apply (H.reachUntil_unfold C Q B v).mpr
    rcases h with hit | ⟨holds, keep⟩
    · exact .inl (goal related hit)
    · exact .inr ⟨guard related holds, step.cpre (fun {_ _} hr (hy : Y _) => hy _ hr) related keep⟩
  exact G.reachUntil_induction C P A Y closed win t rel

end MatchesFor
end ATL.Game

namespace ATL.Formula
variable {Agent Atom : Type}

/-- F and B specify which coalitions can be matched forward and backward.
Under negation the two obligations exchange places. -/
def SupportedBy (F B : (Agent → Prop) → Prop) : Formula Agent Atom → Prop
  | .atom _ => True
  | .neg f => SupportedBy B F f
  | .disj f g => SupportedBy F B f ∧ SupportedBy F B g
  | .next C f | .always C f => F C ∧ SupportedBy F B f
  | .until C f g => F C ∧ SupportedBy F B f ∧ SupportedBy F B g

theorem SupportedBy.transfer {S T : Type} {M : Model Agent S Atom} {N : Model Agent T Atom}
    {R : S → T → Prop} {F B : (Agent → Prop) → Prop} {f : Formula Agent Atom}
    (ok : SupportedBy F B f)
    (atoms : ∀ ⦃s t⦄, R s t → ∀ p, M.label s p ↔ N.label t p)
    (forth : ∀ C, F C → M.MatchesFor N.toGame R C)
    (back : ∀ C, B C → N.MatchesFor M.toGame (fun t s => R s t) C)
    {s t} (h : R s t) : M.Satisfies f s → N.Satisfies f t := by
  induction f generalizing S T F B with
  | atom p => exact (atoms h p).mp
  | neg f ih =>
    rw [SupportedBy] at ok
    exact fun hn hit => hn (ih (M := N) (N := M) (R := fun t s => R s t) ok
      (fun {_ _} hr p => (atoms hr p).symm) back forth h hit)
  | disj f g ih jh =>
    rw [SupportedBy] at ok
    exact Or.imp (ih ok.1 atoms forth back h) (jh ok.2 atoms forth back h)
  | next C f ih =>
    rw [SupportedBy] at ok
    rw [M.satisfies_next_iff_cpre, N.satisfies_next_iff_cpre]
    exact (forth C ok.1).cpre (fun {_ _} hr => ih ok.2 atoms forth back hr) h
  | always C f ih =>
    rw [SupportedBy] at ok
    exact (forth C ok.1).safe (fun {_ _} hr => ih ok.2 atoms forth back hr) h
  | «until» C f g ih jh =>
    rw [SupportedBy] at ok
    exact (forth C ok.1).reachUntil (fun {_ _} hr => ih ok.2.1 atoms forth back hr)
      (fun {_ _} hr => jh ok.2.2 atoms forth back hr) h

end ATL.Formula
