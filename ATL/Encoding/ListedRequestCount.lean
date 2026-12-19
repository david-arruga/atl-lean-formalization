import ATL.Encoding.ListedRequestModes

namespace ATL.Encoding.Listed.Wire.Pull.Schedule
open Block

def profiles (x : Frame) :=
  ((List.finRange x.states.val).map fun i => entries (x.rows i).menus).sum

def full (x : Frame) :=
  x.states.val * (x.players.val+1) + profiles x * x.players.val

def once (x : Frame) := x.states.val * x.players.val

def requests (m : Mode) (x : Frame) := (rows m x).flatMap Record.external
def localReads (m : Mode) (x : Frame) := (rows m x).flatMap Record.internal

theorem sweep_size (k i : Nat) : (sweep k i).length = k := by simp [sweep]

theorem direct_size (k i n : Nat) :
    (directLog k i n).length = (k+1) + n*k := by
  rw [directLog,List.length_cons,repeat_length,sweep_size,Nat.succ_mul]
  omega

theorem direct_count (x : Frame) : (requests .direct x).length = full x := by
  have aux (ss : List (Fin x.states.val)) :
      (ss.flatMap fun i => directLog x.players.val i.val (entries (x.rows i).menus)).length =
        ss.length*(x.players.val+1) +
        (ss.map fun i => entries (x.rows i).menus).sum*x.players.val := by
    induction ss with
    | nil => simp
    | cons i ss ih =>
      rw [List.flatMap_cons,List.length_append,direct_size,ih,List.length_cons,Nat.succ_mul,
        List.map_cons,List.sum_cons,Nat.add_mul]
      omega
  simp only [requests,rows_eq,List.flatMap_map,outer,full,profiles]
  simpa only [List.length_finRange] using aux (List.finRange x.states.val)

theorem buffered_count (x : Frame) : (requests .buffered x).length = once x := by
  simp [requests,rows_eq,List.flatMap_map,outer,List.length_flatMap,
    sweep_size,List.map_const',List.sum_replicate_nat,once]

theorem internal_eq (x : Frame) : localReads .buffered x = requests .direct x := by
  simp only [requests,localReads,rows_eq,List.flatMap_map,inner,outer]

theorem no_local (x : Frame) : localReads .direct x = [] := by
  simp [localReads,rows_eq,List.flatMap_map,inner]

theorem saved (x : Frame) :
    (requests .direct x).length = (requests .buffered x).length +
      x.states.val + profiles x * x.players.val := by
  rw [direct_count,buffered_count,full,once,Nat.mul_add,Nat.mul_one]

theorem profiles_eq (x : Source) :
    profiles (prefixOf x) = x.target.game.transitionCount := by
  rw [GameBounds.count_eq]
  rfl

theorem each_state (x : Source) :
    x.states.val ≤ profiles (prefixOf x) := by
  rw [profiles_eq]
  exact GameBounds.state_le x.target

end ATL.Encoding.Listed.Wire.Pull.Schedule
