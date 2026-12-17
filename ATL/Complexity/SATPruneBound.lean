import ATL.Complexity.SATPruneMachine

/-! A sufficient row-test contract for the supplied-signature upper
bound. No implementation of the strategic row test is assumed globally. -/
namespace ATL.Complexity.SATPruneBound
open Encoding SATCanvas SATPruneMachine

private theorem arithmetic (b r t e : Nat) (big : 32 ≤ e) (lb : b ≤ e)
    (lr : r ≤ e) (lt : t ≤ e) (base : 2^(11*b+36) ≤ e) :
    2^(11*b+36) + cost b r t ≤ e^7 := by
  have grow (n : Nat) : 32*e^n ≤ e^(n+1) := by
    rw [Nat.pow_succ,Nat.mul_comm 32]
    exact Nat.mul_le_mul_left _ big
  have a := grow 1
  rw [Nat.pow_one] at a
  have c := grow 2
  have d := grow 3
  have f := grow 4
  have g := grow 5
  have h := grow 6
  change 32*e ≤ e^2 at a
  change 32*e^2 ≤ e^3 at c
  change 32*e^3 ≤ e^4 at d
  change 32*e^4 ≤ e^5 at f
  change 32*e^5 ≤ e^6 at g
  change 32*e^6 ≤ e^7 at h
  have row (u : Nat) (hu : u ≤ 3*e) : SATBankRound.budget b r u ≤ e^4 := by
    have le : SATBankRound.price b r u ≤ e^2 := by unfold SATBankRound.price; omega
    have cap := Nat.mul_le_mul lr le
    rw [Nat.mul_comm e,Nat.pow_succ e 2 |>.symm] at cap
    change r * SATBankRound.price b r u ≤ e^3 at cap
    unfold SATBankRound.budget
    omega
  have round : SATBankLoop.price b r t ≤ e^5 := by
    have := row t (by omega)
    unfold SATBankLoop.price
    omega
  have it := Nat.mul_le_mul (show r+1 ≤ 2*e by omega) round
  rw [Nat.mul_assoc,Nat.mul_comm e (e^5),← Nat.pow_succ] at it
  change (r+1)*SATBankLoop.price b r t ≤ 2*e^6 at it
  have endTest := row (2*b+7) (by omega)
  unfold cost SATBankLoop.budget finish
  omega

theorem clock (T : Nat → Nat) (c k : Nat) (h : ∀ b, T b ≤ 2^(c*(b+2)^k)) (b : Nat) :
    time T b ≤ 2^((7*(c+20))*(b+2)^(k+1)) := by
  let z := (c+20)*(b+2)^(k+1)
  have lc : c*(b+2)^k ≤ z := Nat.mul_le_mul (by omega)
    (Nat.pow_le_pow_right (by omega) (by omega))
  have lb : 20*(b+2) ≤ z := Nat.mul_le_mul (by omega)
    (by simpa using Nat.pow_le_pow_right (n := b+2) (by omega) (by omega : 1 ≤ k+1))
  rw [Nat.mul_assoc,Nat.mul_comm 7,Nat.pow_mul]
  apply arithmetic b _ _ (2^z)
  · exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 5 ≤ z)
  · exact Nat.le_trans (by omega : b ≤ z) (Nat.le_of_lt Nat.lt_two_pow_self)
  · exact Nat.pow_le_pow_right (by decide) (by omega)
  · exact Nat.le_trans (h b) (Nat.pow_le_pow_right (by decide) lc)
  · exact Nat.pow_le_pow_right (by decide) (by omega)

theorem sufficient {m : Nat} (M : Machine m space) (T : Nat → Nat)
    (test : Implements M T) (c k : Nat) (h : ∀ b, T b ≤ 2^(c*(b+2)^k)) :
    InEXPTIME SATInput.language :=
  InEXPTIME.of_bound ⟨_,_,machine M,compose M T test⟩ _ _ (clock T c k h)

end ATL.Complexity.SATPruneBound
