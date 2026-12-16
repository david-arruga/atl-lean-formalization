import ATL.Complexity.MenuComparison

/-! The number of emitted pairs is at most the number of profiles
minus the number of states. Forced menus contribute only to the scan. -/
namespace ATL.Complexity.MenuVolume
open Encoding SharedTable
variable {k q p : Nat} (d : Dense k q p)

def count (ss : List (Fin q)) := (ss.map fun i => (DenseMachine.row d i).size).sum
def active := count d (List.finRange q)

theorem sum (ss : List (Fin q)) :
    MenuTrace.time d ss = ss.length*(4*k+6)+3*count d ss := by
  induction ss with
  | nil => simp [MenuTrace.time,count]
  | cons s ss ih =>
    simp only [MenuTrace.time,count,List.map_cons,List.sum_cons,List.length_cons,
      Nat.succ_mul,MenuRow.time] at *
    omega

theorem exactTime : MenuSetup.time d = q*(4*k+6)+3*active d+1 := by
  rw [MenuSetup.time,sum,List.length_finRange,active]

variable (x : GameInput)
local notation "Q" => x.states.val
local notation "M" => x.game.transitionCount
local notation "D" => dense x

theorem capacity (ss : List (Fin Q)) : count D ss + ss.length ≤ DenseTrace.count D ss := by
  induction ss with
  | nil => simp [count,DenseTrace.count]
  | cons s ss ih =>
    have h := ActiveMenus.size (spec x).active[s.val]
    rw [EndpointDirectory.volume_eq] at h
    have e : (DenseMachine.row D s).size = (spec x).active[s.val].length := by
      simp [DenseMachine.row,spec,← DirectoryScan.eq,DirectoryScan.compile]
    change (spec x).active[s.val].length+1 ≤ (D).targets[s.val].size at h
    simp only [count,DenseTrace.count,List.map_cons,List.sum_cons,List.length_cons] at *
    omega

theorem bound : active D + Q ≤ M := by
  have h := capacity x (List.finRange Q)
  rw [DenseSetup.total,List.length_finRange] at h
  exact h

end ATL.Complexity.MenuVolume
