import ATL.Complexity.SATProfileStrip

/-! Increment the digit of the first player with space left.
Overflow returns the zero profile. -/
namespace ATL.Complexity.SATProfileStep
open SATProfileStrip

def bump (w : Nat) : List Nat → Bool × List Nat
  | [] => (false,[])
  | d :: ds => if d < w then (true,(d+1) :: ds)
    else ((bump w ds).1,0 :: (bump w ds).2)

theorem split (w n i : Nat) :
    code w (n+1) i = i%(w+1) :: code w n (i/(w+1)) := rfl

theorem next (w n i : Nat) (lt : i < (w+1)^n) :
    bump w (code w n i) = (decide (i+1 < (w+1)^n),code w n (i+1)) := by
  induction n generalizing i with
  | zero =>
    rw [Nat.pow_zero,decide_eq_false (by omega : ¬ i+1 < 1)]
    rfl
  | succ n ih =>
    rw [Nat.pow_succ] at lt ⊢
    have low := Nat.mod_lt i (by omega : 0 < w+1)
    have div := (Nat.div_lt_iff_lt_mul (by omega : 0 < w+1)).mpr lt
    have eq := Nat.mod_add_div i (w+1)
    have le := Nat.mul_le_mul_right (w+1) div
    rw [Nat.succ_mul,Nat.mul_comm (i/(w+1))] at le
    rw [split,split,bump]
    by_cases h : i%(w+1) < w
    · have d : (i+1)/(w+1) = i/(w+1) := by
        apply Nat.div_eq_of_lt_le
        · rw [Nat.mul_comm]; omega
        · rw [Nat.succ_mul,Nat.mul_comm]; omega
      have e := Nat.mod_add_div (i+1) (w+1)
      rw [d] at e
      rw [if_pos h,d,show (i+1)%(w+1) = i%(w+1)+1 by omega,decide_eq_true (by omega)]
    · have e : i+1 = (i/(w+1)+1)*(w+1) := by rw [Nat.succ_mul,Nat.mul_comm]; omega
      have d : (i+1)/(w+1) = i/(w+1)+1 := by
        conv => lhs; rw [e,Nat.mul_div_cancel _ (by omega : 0 < w+1)]
      have z : (i+1)%(w+1) = 0 := by rw [e,Nat.mul_mod_left]
      have c : decide (i+1 < (w+1)^n*(w+1)) = decide (i/(w+1)+1 < (w+1)^n) := by
        apply Bool.eq_iff_iff.mpr
        rw [decide_eq_true_eq,decide_eq_true_eq,← Nat.div_lt_iff_lt_mul (by omega : 0 < w+1),d]
      rw [if_neg h,ih _ div,c,d,z]

theorem wrap (w n : Nat) : code w n ((w+1)^n) = code w n 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [split,split,Nat.pow_succ,Nat.mul_mod_left,Nat.mul_div_cancel _ (by omega : 0 < w+1),
      Nat.zero_mod,Nat.zero_div,ih]

end ATL.Complexity.SATProfileStep
