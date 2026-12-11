import ATL.Satisfiability.SuccessorType
import ATL.Satisfiability.Input
import ATL.Model.NumberedUntil
import ATL.Game.Attractor
import ATL.Model.FiniteCheck
import ATL.Model.FinitePredecessor
import ATL.Model.StrategicDual
import ATL.Deduction.Soundness
import ATL.Model.Positional
import ATL.Game.Release

/-!
The two simultaneous choices from AHK (2002), §3.2, p. 686.
State 0 is the choice state. States 1 through 4 record the pairs of bits
00, 01, 10 and 11. We complete the table with self-loops at these states.
-/
namespace ATL.Examples.MatchingBits

private def result (x y : Fin 2) : Fin 5 :=
  if x = 0 then (if y = 0 then 1 else 2) else (if y = 0 then 3 else 4)

/-- The only atom holds precisely at the two outcomes with matching bits. -/
def game : FiniteCGS 2 5 1 where
  players_pos := by decide
  moveCount := fun _ _ => 2
  moves_pos := fun _ _ => by decide
  label := fun s _ => s = 1 ∨ s = 4
  transition := fun s j => if s = 0 then result (j 0) (j 1) else s

/-- Empty, singleton and grand coalitions on the same initial transition table. -/
theorem computed_match_regions :
    let matchTarget := fun s : Fin 5 => decide (s = 1 ∨ s = 4)
    [game.cpreBool (fun _ => false) matchTarget 0,
     game.cpreBool (fun a => decide (a = 0)) matchTarget 0,
     game.cpreBool (fun a => decide (a = 1)) matchTarget 0,
     game.cpreBool (fun _ => true) matchTarget 0] = [false, false, false, true] := by
  decide

/-- The order 00, 01, 10, 11 makes early exits visible in the search. -/
theorem match_visit_counts :
    let target := fun s : Fin 5 => decide (s = 1 ∨ s = 4)
    game.cpreStats (fun a => decide (a = 0)) target 0 = (false, 3) ∧
    game.cpreStats (fun _ => true) target 0 = (true, 1) := by
  decide

/-- The attractor answers at 0 for the grand coalition and player 0, respectively. -/
def attractorMatchAnswers : Bool × Bool :=
  let T := fun s : Fin 5 => decide (s = 1 ∨ s = 4)
  (game.attractorCheck (fun _ => True) T 0, game.attractorCheck (fun a => a = 0) T 0)

/-- info: (true, false) -/
#guard_msgs in
#eval attractorMatchAnswers

/-- The numbered arena uses the same target and coalitions as the reference check. -/
def numberedMatchAnswers : Bool × Bool :=
  let T := fun s : Fin 5 => decide (s = 1 ∨ s = 4)
  (game.numberedReach (fun _ => True) T 0, game.numberedReach (fun a => a = 0) T 0)

/-- info: (true, false) -/
#guard_msgs in
#eval numberedMatchAnswers

/-- At the choice state the grand coalition can avoid mismatches forever. Neither
singleton can force its side of the safety/reachability dual in the simultaneous game. -/
def numberedSafetyAnswers : Bool × Bool × Bool :=
  let safe := fun s : Fin 5 => decide (s ≠ 2 ∧ s ≠ 3)
  (game.numberedSafe (fun _ => True) safe 0,
   game.numberedSafe (fun a => a = 0) safe 0,
   game.numberedReach (fun a => a = 1) (fun s => !safe s) 0)

/-- info: (true, false, false) -/
#guard_msgs in
#eval numberedSafetyAnswers

/-- Immediate success, blocked continuation, a winning proposal, an adverse reply,
and an infinite guarded loop without a target. -/
def numberedUntilAnswers : List Bool :=
  let T := fun s : Fin 5 => decide (s = 1 ∨ s = 4)
  let P := fun s : Fin 5 => decide (s = 0)
  [game.numberedUntil (fun _ => False) P T 1,
   game.numberedUntil (fun _ => True) (fun _ => false) T 0,
   game.numberedUntil (fun _ => True) P T 0,
   game.numberedUntil (fun a => a = 0) P T 0,
   game.numberedUntil (fun _ => True) (fun _ => true) T 2]

/-- info: [true, false, true, false, false] -/
#guard_msgs in
#eval numberedUntilAnswers

abbrev equalBits : Formula (Fin 2) (Fin 1) := .atom 0
abbrev first : Fin 2 → Prop := fun a => a = 0

/-- The coalition can reach a state where equality persists under all choices. -/
def reachPermanentMatch (C : Fin 2 → Prop) : Formula (Fin 2) (Fin 1) :=
  .until C (.disj equalBits (.neg equalBits)) (.always (fun _ => False) equalBits)

def permanentMatchAnswers (C : Fin 2 → Prop) [DecidablePred C] : List Bool :=
  let labels (s : Fin 5) (_ : Fin 1) : Decidable (s = 1 ∨ s = 4) := inferInstance
  let choices : (reachPermanentMatch C).CoalitionDecisions :=
    ⟨inferInstance, ((), ()), (fun _ => isFalse id), ()⟩
  (List.finRange 5).map (game.check labels (reachPermanentMatch C) choices)

theorem permanentMatchAnswers_expected :
    permanentMatchAnswers (fun _ => True) = [true, true, false, false, true] ∧
    permanentMatchAnswers (fun a => a = 0) = [false, true, false, false, true] := by
  decide

/-- Check the nested reachability/safety objective directly from membership bits.
Both players can reach permanent equality. Player zero alone cannot. -/
private def explicitMatch (coalition : Vector Bool 2) : InputFormula 2 1 :=
  let atom : InputFormula 2 1 := .atom 0
  .until coalition (.disj atom (.neg atom)) (.always #v[false, false] atom)

theorem explicitMatch_expected :
    let labels (s : Fin 5) (_ : Fin 1) : Decidable (s = 1 ∨ s = 4) := inferInstance
    (explicitMatch #v[true, true]).check game labels 0 = true ∧
      (explicitMatch #v[true, false]).check game labels 0 = false := by
  decide

/-- A mismatch response exists for each proposal by player zero, although player
one cannot force a mismatch uniformly. The grand coalition can force equality. -/
theorem signedNextAnswers :
    let a : InputFormula 2 1 := .atom 0
    let labels (s : Fin 5) := if s = 1 ∨ s = 4 then [a] else [.neg a]
    let positive := InputFormula.next #v[true, true] a
    let blocked := InputFormula.neg (.next #v[true, false] a)
    let uniform := InputFormula.next #v[false, true] (.neg a)
    TypeElimination.checkNext game 0 [positive, blocked] labels = true ∧
      TypeElimination.checkNext game 0 [positive, uniform] labels = false := by decide

private theorem next_matches (j : Fin 2 → Fin 2) :
    game.toModel.Satisfies equalBits (game.toModel.next 0 j) ↔ j 0 = j 1 := by
  have table : ∀ x y : Fin 2, (result x y = 1 ∨ result x y = 4) ↔ x = y := by decide
  exact table _ _

/-- Each proposed bit of the first player has an unequal completion. -/
theorem first_cannot_force_match : ¬ game.toModel.Satisfies (.next first equalBits) 0 := by
  rw [game.toModel.satisfies_next_iff_cpre]
  rintro ⟨m, hm⟩
  let x : Fin 2 := m 0 rfl
  let j (a : Fin 2) := if a = 0 then x else x + 1
  have hj : game.toModel.Compatible first 0 m j := by
    rintro a rfl
    simp [j, x]
  have unequal : ∀ b : Fin 2, b ≠ b + 1 := by decide
  exact unequal x ((next_matches j).mp (hm j hj))

/-- Each proposed bit of the complementary player has an equal completion. -/
theorem second_cannot_force_mismatch :
    ¬ game.toModel.Satisfies (.next (fun a => ¬ first a) (.neg equalBits)) 0 := by
  rw [game.toModel.satisfies_next_iff_cpre]
  rintro ⟨m, hm⟩
  let x : Fin 2 := m 1 (by decide)
  let j (_ : Fin 2) := x
  have hj : game.toModel.Compatible (fun a => ¬ first a) 0 m j := by
    intro a ha
    have e : a = 1 := by change a ≠ 0 at ha; omega
    subst a
    rfl
  exact hm j hj ((next_matches j).mpr rfl)

/-- A mismatch can answer each proposal, but no fixed opponent strategy guarantees it. -/
theorem response_order_gap :
    (∀ F : game.toModel.Strategy first, ∃ H : game.toModel.Strategy (fun a => ¬ first a),
      ¬ game.toModel.Satisfies equalBits (game.toModel.profilePlay F H 0 1)) ∧
    ¬ (∃ H : game.toModel.Strategy (fun a => ¬ first a), ∀ F : game.toModel.Strategy first,
      ¬ game.toModel.Satisfies equalBits (game.toModel.profilePlay F H 0 1)) := by
  let P (u : Nat → Fin 5) := ¬ game.toModel.Satisfies equalBits (u 1)
  constructor
  · apply (game.toModel.unavoidable_iff_strategy_responses first 0 P).mp
    rw [game.toModel.unavoidable_iff]
    simp only [P, Classical.not_not]
    exact first_cannot_force_match
  · exact fun h => second_cannot_force_mismatch
      ((game.toModel.complement_enforces_iff_uniform_response first 0 P).mpr h)

/-- The converse of one-step regularity fails at the initial state. -/
theorem regularity_converse_fails :
    ¬ ((¬ game.toModel.Satisfies (.next (fun a => ¬ first a) (.neg equalBits)) 0) →
      game.toModel.Satisfies (.next first equalBits) 0) :=
  fun converse => first_cannot_force_match (converse second_cannot_force_mismatch)

/-- Even allowing redundant actions, no single player controls state 0. -/
theorem no_controller_at_choice : ¬ ∃ a, game.toModel.Controls 0 a := by
  rintro ⟨_, control⟩
  apply second_cannot_force_mismatch
  rw [game.toModel.satisfies_next_iff_cpre]
  apply (control.cpre_duality first (game.toModel.Satisfies equalBits)).mp
  exact fun force => first_cannot_force_match ((game.toModel.satisfies_next_iff_cpre ..).mpr force)

/-- Soundness turns the finite countermodel into a syntactic
non-derivability theorem over the signature with two players and one atom. -/
theorem regularity_converse_not_derivable :
    ¬ Derivable 0 (.imp (.neg (.next (fun a => ¬ first a) (.neg equalBits))) (.next first equalBits)) := by
  intro derivation
  exact regularity_converse_fails ((game.toModel.satisfies_imp ..).mp (derivation.sound game 0))

/-- The players can choose matching zeroes. In the resulting absorbing
state even the empty coalition can maintain the match forever. -/
theorem match_then_always_positional :
    game.toModel.SatisfiesPositional
      (.next (fun _ => True) (.always (fun _ => False) equalBits)) 0 := by
  rw [game.toModel.satisfiesPositional_eq, game.toModel.satisfies_next_iff_cpre]
  refine ⟨fun _ _ => (0 : Fin 2), fun j agree => ?_⟩
  have atOne : game.toModel.next 0 j = 1 := by
    change result (j 0) (j 1) = 1
    rw [agree 0 trivial, agree 1 trivial]
    rfl
  rw [atOne]
  apply game.toModel.safe_of_invariant _ _ (fun s => s = 1) _ _ rfl
  rintro _ rfl
  exact ⟨Or.inl rfl, ⟨fun _ h => False.elim h, fun _ _ => rfl⟩⟩

/-- Strong until with a guard true only at the choice state reproduces
the one-step conflict. Neither side can enforce its objective. -/
theorem until_release_gap :
    (¬ game.toModel.reachUntil first (· = 0) (game.toModel.Satisfies equalBits) 0) ∧
    ¬ game.toModel.release (fun a => ¬ first a) (· ≠ 0)
      (fun s => ¬ game.toModel.Satisfies equalBits s) 0 := by
  have miss : ¬ game.toModel.Satisfies equalBits 0 := by
    exact (by decide : ¬ ((0 : Fin 5) = 1 ∨ (0 : Fin 5) = 4))
  have leaves (j : Fin 2 → Fin 2) : game.toModel.next 0 j ≠ 0 := by
    have nonzero : ∀ x y, result x y ≠ 0 := by decide
    exact nonzero _ _
  constructor
  · intro win
    apply first_cannot_force_match
    apply (game.toModel.satisfies_next_iff_cpre ..).mpr
    obtain ⟨_, m, keep⟩ := ((game.toModel.reachUntil_unfold ..).mp win).resolve_left miss
    refine ⟨m, fun j agree => ?_⟩
    exact ((game.toModel.reachUntil_unfold ..).mp (keep j agree)).elim id
      (fun cont => (leaves j cont.1).elim)
  · intro block
    apply second_cannot_force_mismatch
    apply (game.toModel.satisfies_next_iff_cpre ..).mpr
    have step := (game.toModel.release_postfixed block).2.resolve_left (fun h => h rfl)
    exact game.toModel.cpre_mono _ (fun _ next => (game.toModel.release_postfixed next).1) step

end ATL.Examples.MatchingBits
