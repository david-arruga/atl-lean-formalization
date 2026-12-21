import ATL.Encoding.ArrivalFeedHalt

/-! Charge each intermediate unary product to the number of input
destination bits. This uses positive arities and a positive state width. -/
namespace ATL.Encoding.Listed.Forward.Feed
open Slices

theorem charge (m z : Nat) (a : 0 < m) (b : 0 < z) : price m 0 z + 1 ≤ 11*(m*z) := by
  have g := Nat.le_mul_of_pos_right m b
  have h := Nat.le_mul_of_pos_left z a
  unfold price
  rw [Nat.mul_add,Nat.mul_left_comm z 2,Nat.mul_comm z m,Nat.mul_comm z 3]
  omega

theorem cost (f : Menus k) (m : Nat) (pos : 0 < m) :
    menuTime f m ≤ 1 + 11*k*(m*entries f) := by
  induction k generalizing m with
  | zero => simp [menuTime]
  | succ k ih =>
    have a := (f 0).property
    have e := ih (tailMenus f) (m*(f 0).val) (Nat.mul_pos pos a)
    have g := charge m (f 0).val pos a
    have z := Nat.le_mul_of_pos_right (m*(f 0).val) (entries_pos (tailMenus f))
    rw [menuTime,entries,Nat.mul_comm (entries _),← Nat.mul_assoc m,
      Nat.mul_succ 11,Nat.add_mul]
    omega

theorem bound (u b : Nat) (r : GameRow k p q) :
    rowTime (indexWidth q) u b (strip r) ≤
      RowMachine.time u b (strip r) + (11*k+6)*r.size + 9 := by
  have g := cost r.menus (indexWidth q) (indexWidth_pos q)
  rw [Nat.mul_comm (indexWidth q)] at g
  have l : (strip r).dest.length = entries r.menus*indexWidth q := by
    exact tableBlock_length r.menus r.next
  have z : (strip r).dest.length ≤ r.size := by rw [l,GameRow.size]; omega
  have a : indexWidth q ≤ (strip r).dest.length := by
    rw [l]
    exact Nat.le_mul_of_pos_left _ (entries_pos _)
  have f : k ≤ r.size := Nat.le_trans (RowMachine.players _) (Layer.input_le r)
  have h : p ≤ r.size := by rw [GameRow.size]; omega
  have e := Nat.mul_le_mul_left (11*k) z
  rw [← l] at g
  rw [rowTime,headerTime,Nat.add_mul]
  change menuTime (strip r).menus _ ≤ _ at g
  have := duration u b (strip r)
  omega

end ATL.Encoding.Listed.Forward.Feed
