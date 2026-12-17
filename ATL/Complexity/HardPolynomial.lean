import ATL.Complexity.HardWord

/-! A polynomial output length for the semantic translation on words.
No time bound on a transducer is assumed or inferred here. -/
namespace ATL.Complexity.HardPolynomial
open Encoding HardReduction HardWord

theorem dimensionBound (n a k x : Nat) (hx : 2 ≤ x) :
    dimension n a (x^k+x) ≤ (4+overhead n a)*x^(max k 1) := by
  have hk : x^k ≤ x^(max k 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hl : x ≤ x^(max k 1) := by
    simpa using Nat.pow_le_pow_right (n := x) (by omega) (show 1 ≤ max k 1 by omega)
  have pad := Nat.mul_le_mul_right (overhead n a) (show 1 ≤ x^(max k 1) by omega)
  rw [Nat.one_mul, Nat.mul_comm _ (overhead n a)] at pad
  rw [Nat.add_mul]
  unfold dimension
  omega

def coefficient (n a : Nat) := 221*(4+overhead n a)^3

theorem length {n a : Nat} (M : Machine n a) (k : Nat) (w : Word) :
    (output M w ((w.length+2)^k)).length ≤ coefficient n a * (w.length+2)^(max k 1 * 3) := by
  apply Nat.le_trans (HardWord.size ..)
  unfold coefficient
  rw [Nat.mul_assoc 221, Nat.pow_mul, ← Nat.mul_pow]
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  rw [Nat.add_assoc]
  exact dimensionBound n a k _ (by omega)

theorem translation {L : Language} (h : InEXPTIME L) :
    ∃ (f : Word → Word) (j : Nat), ∀ w,
      (SATInput.language (f w) ↔ L w) ∧ (f w).length ≤ (w.length+2)^j := by
  obtain ⟨k,n,a,M,hm⟩ := semantic h
  exact ⟨fun w => output M w ((w.length+2)^k),coefficient n a + max k 1 * 3,fun w =>
    ⟨(HardWord.correct ..).trans (hm w),Nat.le_trans (length M k w) (absorb_coefficient ..)⟩⟩

end ATL.Complexity.HardPolynomial
