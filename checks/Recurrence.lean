import ATL.Expressiveness.FiniteRecurrence
import ATL.Expressiveness.RecurrencePolarity

/-! Inspect the smallest two-level table independently of the size bound.
The upper pulse loops through the upper quiet state. The lower pulse
cannot be entered from the lower quiet state. -/
namespace ATL.Checks.Recurrence
open ATL.Recurrence

def rows (b : Bool) : List (List Nat) :=
  (List.finRange 4).map fun s => (List.finRange 4).map fun j =>
    ((table 1 b).transition s (fun _ => j)).val

theorem transitions (b : Bool) : rows b =
    [[0,0,0,0], [0,0,0,0], [0,1,2,3], [2,2,2,2]] := by
  cases b <;> decide

theorem polarity :
    ¬ recurring (table 1 true) 0 ∧ recurring (table 1 true) 2 ∧
    persistent (table 1 false) 0 ∧ ¬ persistent (table 1 false) 2 := by
  rw [recurring_iff, recurring_iff, persistent_iff, persistent_iff]
  exact ⟨below_stops (by decide), top_often 1, below_stops (by decide),
    fun no => no (top_often 1)⟩

/-- At the middle quiet state, a pulse remains possible after any amount
of waiting. There is still no path on which pulses recur forever. -/
theorem wait_then_pulse :
    let i : Level 2 := ⟨1, by decide⟩
    let j : Level 2 := ⟨0, by decide⟩
    edge (false,i) (false,i) ∧ edge (false,i) (true,j) ∧ ¬ EGF edge pulse (false,i) :=
  ⟨ATL.Recurrence.wait _, by decide, below_stops (by decide)⟩

theorem threshold_visible :
    let f : Formula Unit Unit := .next (fun _ => True) (.atom ())
    ¬ (model 1).Satisfies f (lower 0) ∧ (model 1).Satisfies f (upper 0) := by
  dsimp only
  rw [Model.satisfies_next_iff_cpre, Model.satisfies_next_iff_cpre, ex, ex]
  constructor
  · rintro ⟨⟨b,i⟩, step, hit⟩
    change b = true at hit
    subst b
    simp [edge, lower] at step
  · exact ⟨(true, top 1), by decide, rfl⟩

end ATL.Checks.Recurrence
