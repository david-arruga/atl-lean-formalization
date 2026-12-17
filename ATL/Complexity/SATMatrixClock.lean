import ATL.Complexity.SATMatrixDecision

/-! The two register loops cost polynomial overhead around the
single-exponential search for a live successor. -/
namespace ATL.Complexity.SATMatrixClock
open SATRegisterClock

theorem visitor (n : Nat) :
    SATMatrixMatch.budget n (SATRegisterEqual.budget n)+1 ≤ 2^(10*n+48) := by
  apply Nat.le_trans _ (SATBoundedClock.poly n)
  change SATSlotMatch.budget n (SATRegisterEqual.budget n)+1 ≤ _
  have h := SATSlotMatch.bound n (SATRegisterEqual.budget n)
  have q := scale _ _ _ _ (SATRegisterEqual.bound n)
  rw [Nat.add_mul,Nat.one_mul] at q
  rw [Nat.mul_assoc 4] at h
  have := Nat.pow_le_pow_right (n := n+5) (by omega) (by decide : 7 ≤ 10)
  have := Nat.pow_le_pow_right (n := n+5) (by omega) (by decide : 8+1 ≤ 10)
  have := grow n 10 (by decide)
  omega

theorem scan (n : Nat) : SATMatrixPair.budget n ≤ 2^(18*n+53) := by
  have h := SATChildClock.single n _ (SATMatrixMatch.budget n (SATRegisterEqual.budget n))
    (Nat.le_refl (2^(4*n)))
  rw [show 18*n+53 = 8*n+5+(10*n+48) by omega,Nat.pow_add]
  exact Nat.le_trans h (Nat.mul_le_mul_left _ (visitor n))

theorem overhead (n c : Nat) :
    SATMatrixAll.clock n c ≤ 2^(10*n+48)+(n+1)*c := by
  have p : SATMatrixAll.price n c ≤ 68020*(n+5)^9+c := by
    have := locate n
    have := grow n 9 (by decide)
    unfold SATMatrixAll.price SATMatrixCursor.price; omega
  have u := Nat.mul_le_mul_left (n+1) p
  rw [Nat.mul_add] at u
  have h := scale n 9 68020 _ (Nat.le_refl _)
  simp only [Nat.reduceAdd] at h
  have := grow n 10 (by decide)
  have := SATBoundedClock.poly n
  unfold SATMatrixAll.clock; omega

theorem loop (n c k : Nat) (h : c ≤ 2^k) (le : 10*n+48 ≤ k) :
    SATMatrixAll.clock n c ≤ 2^(n+k+1) := by
  have a : n+1 ≤ 2^n := Nat.lt_two_pow_self
  have b := Nat.mul_le_mul a h
  rw [← Nat.pow_add] at b
  have := Nat.pow_le_pow_right (n := 2) (by decide) (by omega : 10*n+48 ≤ n+k)
  have := overhead n c
  rw [Nat.pow_succ]
  omega

theorem bound (n : Nat) : SATMatrixNext.cost n ≤ 2^(28*(n+2)^1) := by
  have a := loop n _ _ (scan n) (by omega)
  have b := loop n _ _ a (by omega)
  exact Nat.le_trans b (Nat.pow_le_pow_right (by decide) (by rw [Nat.pow_one]; omega))

end ATL.Complexity.SATMatrixClock
