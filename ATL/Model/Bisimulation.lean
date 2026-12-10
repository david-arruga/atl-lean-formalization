import ATL.Game.Always
import ATL.Game.Until

/-! Alternating bisimulation for concurrent models with the same agents and
atoms. The two games may have different states and state-dependent actions.
See Laroussinie, Markey and Oreiby, *On the Expressiveness and Complexity
of ATL*, FoSSaCS 2007, the alternating-bisimulation clauses before Theorem 10. -/
namespace ATL.Game
variable {Agent S T : Type}

/-- Each coalition move is matched before seeing the opponent's response.
Every successor allowed by the matching move must have a related witness. -/
def MatchesMovesAt (G : Game Agent S) (H : Game Agent T) (R : S → T → Prop) (s : S) (t : T) : Prop :=
  ∀ C (m : G.CoalitionMove C s), ∃ k : H.CoalitionMove C t,
    ∀ t', H.moveOutcome C t k t' → ∃ s', G.moveOutcome C s m s' ∧ R s' t'

def MatchesMoves (G : Game Agent S) (H : Game Agent T) (R : S → T → Prop) : Prop :=
  ∀ ⦃s t⦄, R s t → G.MatchesMovesAt H R s t

namespace MatchesMoves
variable {G : Game Agent S} {H : Game Agent T} {R : S → T → Prop}

theorem cpre (step : G.MatchesMoves H R) (C : Agent → Prop) {P : S → Prop} {Q : T → Prop}
    (lift : ∀ ⦃s t⦄, R s t → P s → Q t) {s t} (rel : R s t) (win : G.cpre C P s) :
    H.cpre C Q t := by
  obtain ⟨m, force⟩ := win
  obtain ⟨k, matchSucc⟩ := step rel C m
  refine ⟨k, fun j hj => ?_⟩
  obtain ⟨_, ⟨i, hi, rfl⟩, related⟩ := matchSucc _ ⟨j, hj, rfl⟩
  exact lift related (force i hi)

/-- The relational image of the source safety region is a target invariant. -/
theorem safe (step : G.MatchesMoves H R) (C : Agent → Prop) {P : S → Prop} {Q : T → Prop}
    (lift : ∀ ⦃s t⦄, R s t → P s → Q t) {s t} (rel : R s t) (win : G.safe C P s) :
    H.safe C Q t := by
  let I t := ∃ s, R s t ∧ G.safe C P s
  apply H.safe_of_invariant C Q I _ t ⟨s, rel, win⟩
  rintro _ ⟨u, related, safeAt⟩
  obtain ⟨holds, keep⟩ := G.safe_postfixed safeAt
  exact ⟨lift related holds, step.cpre C (Q := I) (fun {_ _} hr hs => ⟨_, hr, hs⟩) related keep⟩

/-- Until induction uses all related target states at a source state.
It requires neither finite branching nor a common deadline for all paths. -/
theorem reachUntil (step : G.MatchesMoves H R) (C : Agent → Prop)
    {P A : S → Prop} {Q B : T → Prop}
    (guard : ∀ ⦃s t⦄, R s t → P s → Q t) (goal : ∀ ⦃s t⦄, R s t → A s → B t)
    {s t} (rel : R s t) (win : G.reachUntil C P A s) : H.reachUntil C Q B t := by
  let Y s := ∀ t, R s t → H.reachUntil C Q B t
  have closed (u : S) (h : G.untilStep C P A Y u) : Y u := by
    intro v related
    apply (H.reachUntil_unfold C Q B v).mpr
    rcases h with hit | ⟨holds, keep⟩
    · exact .inl (goal related hit)
    · exact .inr ⟨guard related holds, step.cpre C (fun {_ _} hr (hy : Y _) => hy _ hr) related keep⟩
  exact G.reachUntil_induction C P A Y closed win t rel

end MatchesMoves
end ATL.Game

namespace ATL.Model
variable {Agent Atom S T : Type}

/-- Pointwise alternating bisimulation, with matching for every coalition
in both directions and agreement on every atomic proposition. -/
structure AlternatingBisimulation (M : Model Agent S Atom) (N : Model Agent T Atom)
    (R : S → T → Prop) : Prop where
  atoms : ∀ ⦃s t⦄, R s t → ∀ p, M.label s p ↔ N.label t p
  forth : M.MatchesMoves N.toGame R
  back : N.MatchesMoves M.toGame (fun t s => R s t)

namespace AlternatingBisimulation
variable {M : Model Agent S Atom} {N : Model Agent T Atom} {R : S → T → Prop}

/-- Alternating-bisimilar states agree on all classical ATL state formulas. -/
theorem satisfies_iff (b : AlternatingBisimulation M N R) (f : Formula Agent Atom)
    {s t} (h : R s t) : M.Satisfies f s ↔ N.Satisfies f t := by
  induction f generalizing s t with
  | atom p => exact b.atoms h p
  | neg f ih => exact not_congr (ih h)
  | disj f g ih jh => exact or_congr (ih h) (jh h)
  | next C f ih =>
    rw [M.satisfies_next_iff_cpre, N.satisfies_next_iff_cpre]
    exact ⟨b.forth.cpre C (fun {_ _} hr => (ih hr).mp) h, b.back.cpre C (fun {_ _} hr => (ih hr).mpr) h⟩
  | always C f ih =>
    exact ⟨b.forth.safe C (fun {_ _} hr => (ih hr).mp) h, b.back.safe C (fun {_ _} hr => (ih hr).mpr) h⟩
  | «until» C f g ih jh =>
    exact ⟨b.forth.reachUntil C (fun {_ _} hr => (ih hr).mp) (fun {_ _} hr => (jh hr).mp) h,
      b.back.reachUntil C (fun {_ _} hr => (ih hr).mpr) (fun {_ _} hr => (jh hr).mpr) h⟩

end AlternatingBisimulation
end ATL.Model
