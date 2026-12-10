import ATL.Model.FiniteTurnBased

/-! AHK Example 2.2, railway crossing. Agents 0 and 1 are the train and
controller. Atoms 0 through 3 are outside, inside, request and grant. -/
namespace ATL.Examples.Railway

def owner (s : Fin 4) : Fin 2 := if s = 0 ∨ s = 2 then 0 else 1

private def count (s : Fin 4) (a : Fin 2) :=
  if a = owner s then (if s = 1 then 3 else 2) else 1

def game : FiniteCGS 2 4 4 where
  players_pos := by decide
  moveCount := count
  moves_pos := by decide
  label s p := match p.val with
    | 0 => s ≠ 3
    | 1 => s = 3
    | 2 => s = 1
    | _ => s = 2
  transition s j := match s.val, (j (owner s)).val with
    | 0, 0 => 0
    | 0, _ => 1
    | 1, 0 => 2
    | 1, 1 => 0
    | 1, _ => 1
    | 2, 0 => 3
    | 2, _ => 0
    | _, 0 => 3
    | _, _ => 0

theorem turnBased : game.toModel.TurnBased :=
  game.turnBased_iff_moveCount.mpr (fun s => ⟨owner s, fun b hb => by simp [game, count, hb]⟩)

abbrev train : Fin 2 → Prop := (· = 0)
abbrev grant : Formula (Fin 2) (Fin 4) := .atom 3

/-- From a pending request the controller can delay forever. -/
theorem controller_can_withhold :
    game.toModel.Satisfies (.always (fun a => ¬ train a) grant.neg) 1 := by
  apply game.toModel.safe_of_invariant _ _ (fun s => s = 1) _ _ rfl
  rintro _ rfl
  constructor
  · exact (by decide : (1 : Fin 4) ≠ 2)
  · let waiting (a : Fin 2) : game.toModel.Action 1 a :=
      if h : a = 1 then h ▸ (⟨2, by decide⟩ : Fin (count 1 1)) else ⟨0, game.moves_pos 1 a⟩
    refine ⟨fun a _ => waiting a, fun j agree => ?_⟩
    have delay : (j 1).val = 2 := congrArg Fin.val (agree 1 (by decide))
    change game.transition 1 j = 1
    have val : (j (owner 1)).val = 2 := delay
    unfold game
    dsimp only
    rw [val]
    rfl

theorem train_cannot_force_eventual_grant :
    ¬ game.toModel.reachUntil train (fun _ => True) (game.toModel.Satisfies grant) 1 :=
  (turnBased.not_reach_iff_safe_complement train _ 1).mpr controller_can_withhold

end ATL.Examples.Railway
