import ATL.Complexity.ModelCheckingDense

/-! Neither indexed clock needs unbounded-width unit arithmetic.
A word length logarithmic in the sum of the header dimensions
suffices for the checked operands. Fuel is external to the machines. -/
namespace ATL.Complexity.IndexedWidth
open Encoding

def dimension (k q p m n : Nat) := k+q+p+m+n+16
def bits (k q p m n : Nat) := 2*indexWidth (dimension k q p m n)

variable (k q p m n : Nat)
local notation "D" => dimension k q p m n
local notation "B" => LabelSchedule.limit k q p m n

theorem square :
    max (LabelPackRow.limit q p) (B) + 1 ≤ D*D := by
  have a : (n+p)*q ≤ (D)*q := Nat.mul_le_mul_right q (by unfold dimension; omega)
  rw [Nat.add_mul,Nat.mul_comm p q] at a
  have h : q+12 ≤ D := by unfold dimension; omega
  have b := Nat.mul_le_mul_left (D) h
  rw [Nat.mul_add] at b
  unfold LabelPackRow.limit LabelSchedule.limit FetchMachine.limit NextScheduler.bound
  unfold dimension at *
  omega

theorem fits :
    max (LabelPackRow.limit q p) (B) < 2 ^ bits k q p m n := by
  have a := indexWidth_fits (D)
  rw [bits,Nat.two_mul,Nat.pow_add]
  exact Nat.lt_of_succ_le (Nat.le_trans (square k q p m n) (Nat.mul_le_mul a a))

theorem indexed :
    B < 2 ^ bits k q p m n :=
  Nat.lt_of_le_of_lt (Nat.le_max_right ..) (fits k q p m n)

end ATL.Complexity.IndexedWidth
