import ATL.Complexity.Clock

/-! Local bit rules for the succinct CTL computation. Bit zero is
least significant. The empty prefix produces a carry and a borrow. -/
namespace ATL.Complexity.HardBits

def lower (x i : Nat) (b : Bool) := (List.range i).all fun j => x.testBit j == b

theorem lower_succ (x i : Nat) (b : Bool) :
    lower x (i+1) b = ((x.testBit 0 == b) && lower (x/2) i b) := by
  simp [lower,List.range_succ_eq_map,Nat.testBit_succ,Function.comp_def]

theorem increment (x i : Nat) :
    (x+1).testBit i = (x.testBit i ^^ lower x i true) := by
  induction i generalizing x with
  | zero =>
    apply Bool.eq_iff_iff.mpr
    simp [lower]
    omega
  | succ i ih =>
    rw [Nat.testBit_succ,Nat.testBit_succ,lower_succ,Nat.testBit_zero]
    rcases Nat.mod_two_eq_zero_or_one x with h|h
    · simp [h,show (x+1)/2 = x/2 by omega]
    · simp [h,show (x+1)/2 = x/2+1 by omega,ih]

theorem decrement (x i : Nat) (pos : 0 < x) :
    (x-1).testBit i = (x.testBit i ^^ lower x i false) := by
  induction i generalizing x with
  | zero =>
    apply Bool.eq_iff_iff.mpr
    simp [lower]
    omega
  | succ i ih =>
    rw [Nat.testBit_succ,Nat.testBit_succ,lower_succ,Nat.testBit_zero]
    rcases Nat.mod_two_eq_zero_or_one x with h|h
    · simp [h,show (x-1)/2 = x/2-1 by omega,ih _ (by omega : 0 < x/2)]
    · simp [h,show (x-1)/2 = x/2 by omega]

theorem unique {x y d : Nat} (hx : x < 2^d) (hy : y < 2^d)
    (same : ∀ i < d, x.testBit i = y.testBit i) : x = y := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases lt : i < d
  · exact same i lt
  have le := Nat.pow_le_pow_right (n := 2) (by decide) (Nat.le_of_not_gt lt)
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx le),
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hy le)]

end ATL.Complexity.HardBits
