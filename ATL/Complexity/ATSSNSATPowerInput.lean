import ATL.Complexity.ATSSNSATPower
import ATL.Complexity.ATSSNSATInputSize

/-! The length of the intermediate binary SNSAT word is cubic in
a common dimension bound. This estimate concerns the encoding
itself. The indexed writer can use the literal table directly. -/
namespace ATL.Complexity.ATSSNSAT.Power
open Encoding

variable (x : Input.Data)

theorem encoded (B : Nat) (hm : x.m ≤ B) (hn : x.n ≤ B) (hp : x.p ≤ B) :
    (Input.encode x).length ≤ 12*(B+1)^3 := by
  have a := (Input.matrix_bounds x.game.clause).2
  have i : 3*(max (indexWidth x.m) (indexWidth x.p)+2) ≤ 9*(B+1) := by
    have := Nat.log2_le_self (x.m-1)
    have := Nat.log2_le_self (x.p-1)
    unfold indexWidth
    omega
  have b := Nat.mul_le_mul (show x.p ≤ B+1 by omega)
    (Nat.mul_le_mul (show x.n ≤ B+1 by omega) i)
  rw [Nat.mul_left_comm _ 9,Nat.mul_left_comm _ 9,← Nat.pow_two,← Nat.pow_succ'] at b
  change _ ≤ 9*(B+1)^3 at b
  have h := Nat.le_trans a b
  have := Nat.le_self_pow (n := 3) (by decide) (B+1)
  rw [Input.encode_length,Input.payload]
  omega

theorem encoded_scaled (c L d : Nat) (hm : x.m ≤ c*(L+1)^d)
    (hn : x.n ≤ c*(L+1)^d) (hp : x.p ≤ c*(L+1)^d) :
    (Input.encode x).length ≤ 12*(c+1)^3*(L+1)^(d*3) := by
  apply Nat.le_trans (encoded x _ hm hn hp)
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (scale c L d 3)

end ATL.Complexity.ATSSNSAT.Power
