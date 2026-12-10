import ATL.Game.Release
import ATL.CTL.Embedding

/-! A release strategy may allow both kinds of paths mentioned by
Laroussinie–Markey–Oreiby (2008), §4.2, immediately before Theorem 4.3. -/
namespace ATL.Examples.Release

private def game : Model Unit (Fin 4) Unit where
  Action _ _ := Bool
  actionNonempty _ _ := ⟨false⟩
  next s j := if s = 0 then (if j () then 2 else 1) else if s = 1 then 1 else 3
  label _ _ := True

private def P (s : Fin 4) := s = 2
private def Q (s : Fin 4) := s ≠ 3
private abbrev empty : Unit → Prop := fun _ => False

/-- All paths satisfy P release Q. One branch never triggers P, while
another leaves Q one step after the trigger. -/
theorem mixed_outcomes :
    game.release empty P Q 0 ∧ ¬ game.safe empty Q 0 ∧
      ¬ game.reachUntil empty Q (fun s => P s ∧ Q s) 0 := by
  constructor
  · apply game.release_of_postfixed empty P Q Q _ 0 (by decide : (0 : Fin 4) ≠ 3)
    intro s hs
    refine ⟨hs, ?_⟩
    by_cases hit : s = 2
    · exact .inl hit
    apply Or.inr
    apply (game.cpre_empty_iff ..).mpr
    intro j
    have allowed : ∀ s : Fin 4, Q s → s ≠ 2 → ∀ b : Bool,
        Q (if s = 0 then (if b then 2 else 1) else if s = 1 then 1 else 3) := by
      unfold Q; decide
    exact allowed s hs hit (j ())
  · constructor
    · intro win
      have after (s : Fin 4) (h : game.safe empty Q s) (b : Bool) :=
        (game.cpre_empty_iff ..).mp (game.safe_postfixed h).2 (fun _ => b)
      have lost : game.safe empty Q 3 := after 2 (after 0 win true) false
      exact (game.safe_postfixed lost).1 rfl
    · intro win
      let avoid : Nat → Fin 4 := fun i => if i = 0 then 0 else 1
      have path : CTL.PathFrom game.Edge 0 avoid := by
        refine ⟨rfl, fun i => ⟨fun _ => false, ?_⟩⟩
        cases i <;> rfl
      obtain ⟨i, hit, _⟩ := (game.enforces_iff_pathQuantifier .all 0
        (fun v => ∃ n, (P (v n) ∧ Q (v n)) ∧ ∀ j < n, Q (v j))).mp win avoid path
      have never : ¬ P (avoid i) := by cases i <;> simp [P, avoid]
      exact never hit.1

end ATL.Examples.Release
