import ATL.Encoding.RelationGroupCost

namespace ATL.Encoding.Listed.Relation.VM.Rows
open Forward
variable {k p q : Nat} (m : Word)

theorem charge (rs : List (GameRow k p q)) (hm : m.length = k) (N : Nat)
    (h : (rs.flatMap GameRow.bits).length ≤ N) (hq : q ≤ N) :
    elapsed m rs ≤ factor N * ((rs.flatMap GameRow.bits).length+rs.length) := by
  induction rs with
  | nil => exact Nat.zero_le _
  | cons r rs ih =>
    rw [List.flatMap_cons,List.length_append,GameRow.bits_length] at h
    change time m r + elapsed m rs ≤ _
    rw [List.flatMap_cons,List.length_append,GameRow.bits_length,List.length_cons,
      show r.size+(rs.flatMap GameRow.bits).length+(rs.length+1) =
        r.size+1+((rs.flatMap GameRow.bits).length+rs.length) by omega,Nat.mul_add]
    exact Nat.add_le_add (row_le r m hm N (by omega) hq) (ih (by omega))

def budget (N : Nat) := factor N * N + 1

theorem bound (x : Bare.Game) (hm : m.length = x.players.val) (N : Nat)
    (h : (Bare.bits x).length ≤ N) : ticks m x ≤ budget N := by
  have g := Streams.split x
  have e : (Streams.rows x).length = x.states.val := by simp [Streams.rows]
  exact Nat.add_le_add_right (Nat.le_trans
    (charge m (Streams.rows x) hm N (by omega) (by omega)) (Nat.mul_le_mul_left _ (by omega))) 1

end ATL.Encoding.Listed.Relation.VM.Rows
