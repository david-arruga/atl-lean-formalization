import ATL.Encoding.ArrivalCommonClock

/-! Charge each binary increment at the width actually reached. Neither
width pass requires a quadratic estimate in the unary header size. -/
namespace ATL.Encoding.Listed.Forward.Common.Writer
open Wire.Pull.Header

theorem cost_snoc (n : Nat) (a : Word) :
    Gauge.cost (n+1) a = Gauge.cost n a + (2*(Gauge.iterate n a).length+3) := by
  induction n generalizing a with
  | zero => simp [Gauge.cost,Gauge.iterate]
  | succ n ih =>
    rw [Gauge.cost,ih,Gauge.cost.eq_2 a n,Gauge.iterate]; omega

theorem loop_le (n u : Nat) (h : n < u) :
    Gauge.cost n [] ≤ n * (2*indexWidth u+3) := by
  induction n with
  | zero => simp [Gauge.cost]
  | succ n ih =>
    have w := width_eq (n+1)
    rw [pad_length,Nat.add_sub_cancel] at w
    have := Preamble.mono (n+1) u (by omega)
    rw [cost_snoc,Gauge.minimal,List.length_reverse,Nat.succ_mul n]
    exact Nat.add_le_add (ih (by omega)) (by omega)

theorem width_le (n : Nat) (h : 0 < n) :
    Gauge.widthTime n ≤ 2*(n*indexWidth n)+5*n+5 := by
  have a := Nat.le_trans (loop_le (n-1) n (by omega))
    (Nat.mul_le_mul_right (2*indexWidth n+3) (Nat.sub_le n 1))
  rw [Nat.mul_add,Nat.mul_left_comm n 2,Nat.mul_comm n 3] at a
  have b := width_eq n
  rw [pad_length] at b
  have c := Nat.log2_le_self (n-1)
  unfold indexWidth at b
  unfold Gauge.widthTime
  omega

theorem width_setup (k p u q : Nat) (hu : 0 < u) (hq : 0 < q) (h : q ≤ u) :
    setup k p u q ≤ k+p+14*u+6*q+2*(u*indexWidth u)+4*(u*indexWidth q)+22 := by
  have a := width_le u hu
  have b := width_le q hq
  have c := Nat.mul_le_mul_right (indexWidth q) h
  have wu : indexWidth u ≤ u := by
    have := Nat.log2_le_self (u-1); unfold indexWidth; omega
  have wq : indexWidth q ≤ u := Nat.le_trans (Preamble.mono _ _ h) wu
  have e : refCost u (indexWidth q) = 2*(u*indexWidth q)+3*u+1 := by
    rw [refCost,show 1+(indexWidth q+1)+(indexWidth q+1) = 2*indexWidth q+3 by omega,
      Nat.mul_add,Nat.mul_left_comm u 2,Nat.mul_comm u 3]
  rw [setup,e]
  unfold headCost
  omega

end ATL.Encoding.Listed.Forward.Common.Writer
