import ATL.Model.ArrivalSize

/-! No transition enters state 0. Both rows lead to the same sink.
The two arrival records alone miss the only state satisfying atom 0. -/
namespace ATL.Checks.Arrival

def game : FiniteCGS 1 2 1 where
  players_pos := by decide
  moveCount _ _ := 1
  moves_pos _ _ := by decide
  transition _ _ := 1
  label s _ := s = 0

theorem hits_miss (s : Fin 2) (j : (a : Fin 1) → game.toModel.Action s a) :
    ¬ game.toModel.arrival.toModel.Satisfies (.atom 0) (.hit s j) := by
  change ¬ (1 : Fin 2) = 0
  decide

theorem start_recovers :
    game.toModel.arrival.toModel.Satisfies (.atom 0) (.start 0) :=
  (game.toModel.arrival_truth (.atom 0) (.start 0)).mp rfl

theorem sizes : game.copies.length = 4 ∧ game.membershipCount = 4 := by decide

end ATL.Checks.Arrival
