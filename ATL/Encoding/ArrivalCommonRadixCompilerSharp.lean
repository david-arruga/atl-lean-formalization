import ATL.Encoding.ArrivalCommonRadixLower

namespace ATL.Encoding.Listed.Forward.Common.Restricted.Compiler
open Wire.Pull.Project.Expand DirectCost

theorem lower (n : Nat) :
    (n+1)^3 ≤ steps (Full.exampleGame (n+1)) := by
  let g := Full.exampleGame (n+1)
  let x := Bare.attach g
  let s : Forward.State x := (0 : Fin 1)
  let a : Player x := (0 : Fin (n+2))
  have m : x.game.moveCount s a = n+2 := rfl
  have b : burden x s a = (n+1)*(n+1) := by
    change (n+2-(0+1))*(x.game.moveCount s a - 1) = _
    rw [m]
    rfl
  have h := menuFloor x s a (by omega)
  rw [m,b] at h
  have e : (n+1)^3 ≤ RadixRow.total (RadixRow.menu x s a) := by
    rw [Nat.pow_succ,Nat.pow_two,Nat.mul_comm _ (n+1)]
    exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_succ _)) h
  have l : List.finRange x.states.val = [s] := rfl
  have r : List.finRange x.players.val = a :: (List.finRange (n+1)).map Fin.succ :=
    List.finRange_succ
  have z : (n+1)^3 ≤ RadixRow.total (Source.allRows x) := by
    rw [Source.allRows,l,List.flatMap_cons,RadixRow.commands,r,List.flatMap_cons,
      totalAppend,totalAppend,totalAppend,totalAppend]
    omega
  change _ ≤ steps g
  rw [steps,emit,RadixRow.steps]
  unfold x at z
  omega

/-- This particular compiler is worst-case cubic on bare input bits.
The growing signature, including inert players, matters. -/
theorem sharp (n : Nat) :
    let g := Full.exampleGame (n+1)
    N g = 5*(n+1)+11 ∧
    (N g)^3 ≤ 16^3 * steps g ∧
    2*steps g ≤ 3130*(N g)^3 := by
  intro g
  have h : N g = 5*(n+1)+11 := Full.inputSize _
  refine ⟨h,?_,original g⟩
  apply Nat.le_trans (Nat.pow_le_pow_left (show N g ≤ 16*(n+1) by omega) 3)
  rw [Nat.mul_pow]
  exact Nat.mul_le_mul_left _ (lower n)

end ATL.Encoding.Listed.Forward.Common.Restricted.Compiler
