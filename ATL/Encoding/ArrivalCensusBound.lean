import ATL.Encoding.ArrivalCensusHalt

/-! A quadratic uniform budget for counting and restoring all rows.
All intermediate products fit within the final destination segment. -/
namespace ATL.Encoding.Listed.Forward.Census
open Slices

theorem row_le (r : GameRow k p q) :
    rowTime (indexWidth q) (strip r) ≤ (11*k+8)*r.size + 7 := by
  have g := Feed.cost r.menus 1 (by decide)
  rw [Nat.one_mul] at g
  have l : entries r.menus*indexWidth q ≤ r.size := by rw [GameRow.size]; omega
  have a : entries r.menus ≤ r.size :=
    Nat.le_trans (Nat.le_mul_of_pos_right _ (indexWidth_pos _)) l
  have f : k ≤ r.size := Nat.le_trans (RowMachine.players _) (Layer.input_le r)
  have h : p ≤ r.size := by rw [GameRow.size]; omega
  have e := Nat.mul_le_mul_left (11*k) a
  simp only [rowTime,strip,Nat.add_mul,Nat.mul_add,Nat.mul_left_comm (entries r.menus) 2,
    Nat.mul_comm (entries r.menus) 3]
  omega

def budget (N : Nat) := 11*N^2 + 17*N + 3

theorem aggregate (x : GameInput) : time x ≤ budget (encodeGame x).length := by
  let d := indexWidth x.states.val
  let K := 11*x.players.val+8
  have g (ss : List (Forward.State x)) :
      let rs := ss.map fun s => strip (x.rows s)
      elapsed d rs ≤ K * (ss.map fun s => (x.rows s).size).sum + 7*ss.length := by
    induction ss with
    | nil => simp [elapsed]
    | cons s ss ih =>
      have f := row_le (x.rows s)
      simp only [List.map_cons,List.sum_cons,List.length_cons,elapsed,Nat.mul_add,K,d]
        at ih ⊢
      omega
  have h := g (List.finRange x.states.val)
  simp only [List.length_finRange] at h
  let N := (encodeGame x).length
  have e : ((List.finRange x.states.val).map fun s => (x.rows s).size).sum ≤ N := by
    unfold N
    rw [encodeGame_length]
    omega
  have f : x.players.val ≤ N := by unfold N; rw [encodeGame_length]; omega
  have a : x.states.val ≤ N := by unfold N; rw [encodeGame_length]; omega
  have z := Nat.mul_le_mul (show K ≤ 11*N+8 by unfold K; omega) e
  rw [Nat.add_mul (11*N),Nat.mul_assoc 11 N,← Nat.pow_two] at z
  have l : ((parts x).flatMap Feed.raw).length ≤ N := by
    have b := congrArg List.length (Feed.suffix x)
    rw [List.length_drop,List.length_append] at b
    unfold N
    omega
  change elapsed d (parts x) ≤ _ + _ at h
  change price d (parts x) ≤ budget N
  rw [price,budget,show (parts x).length = x.states.val by simp [parts]]
  omega

end ATL.Encoding.Listed.Forward.Census
