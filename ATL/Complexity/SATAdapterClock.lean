import ATL.Complexity.SATAdapterNext

/-! Account for each guard, both slot sweeps, the live bank and
all profiles, including workspace preparation and erasure. -/
namespace ATL.Complexity.SATAdapterClock
open SATRegisterClock

theorem guard (n : Nat) : SATAdapterGuard.cost n ≤ 40000*(n+5)^8 := by
  have a : SATAdapterCount.price n ≤ 16820*(n+5)^7 := by
    have h := SATRankGuard.bound n 0
    simp only [SATRankGuard.budget,Nat.zero_add,Nat.one_mul] at h
    have := grow n 7 (by decide)
    unfold SATAdapterCount.price
    omega
  have b : SATAdapterOwner.price n ≤ 50*(n+5)^2 := by
    have := bit n
    have := grow n 2 (by decide)
    unfold SATAdapterOwner.price
    omega
  have := scale _ _ _ _ a
  have := scale _ _ _ _ b
  simp only [Nat.reduceAdd] at *
  have := grow n 8 (by decide)
  have := Nat.pow_le_pow_right (n := n+5) (by omega) (by decide : 3 ≤ 8)
  have := Nat.pow_le_pow_right (n := n+5) (by omega) (by decide : 4 ≤ 8)
  unfold SATAdapterGuard.cost SATAdapterRanks.cost SATAdapterCount.budget SATAdapterOwner.cost
  omega

theorem matchCost (n : Nat) :
    SATMatrixMatch.budget n (SATAdapterGuard.cost n)+1 ≤ 137000*(n+5)^10 := by
  change SATSlotMatch.budget n _ + 1 ≤ _
  have := SATSlotMatch.bound n (SATAdapterGuard.cost n)
  have h := scale _ _ _ _ (guard n)
  rw [Nat.succ_mul,show 8+1 = 9 by rfl] at h
  have := grow n 9 (by decide)
  have := Nat.pow_le_pow_right (n := n+5) (by omega) (by decide : 7 ≤ 9)
  rw [Nat.mul_assoc 4] at *
  rw [Nat.pow_succ (n+5) 9,Nat.mul_add]
  omega

theorem scan (n : Nat) : SATAdapterScan.scanCost n ≤ 2^(18*n+53) := by
  have h := Nat.le_trans (matchCost n) (SATBoundedClock.poly n)
  rw [show 18*n+53 = 8*n+5+(10*n+48) by omega,Nat.pow_add]
  exact Nat.le_trans (SATChildClock.single n _ _ (Nat.le_refl _)) (Nat.mul_le_mul_left _ h)

theorem bound (n : Nat) : SATAdapterNext.cost n ≤ 2^(30*(n+2)^1) := by
  have p := SATBoundedClock.poly n
  have := SATCommonCheckClock.seek n
  have := grow n 10 (by decide)
  have := Nat.pow_le_pow_right (n := n+5) (by omega) (by decide : 7 ≤ 10)
  have := scan n
  have := Nat.pow_le_pow_right (n := 2) (by decide) (by omega : 10*n+48 ≤ 18*n+53)
  have h : SATAdapterVisit.cost n+4*n+7 ≤ 2^(18*n+53+1) := by
    rw [Nat.pow_succ]
    unfold SATAdapterVisit.cost SATAdapterScan.cost
    omega
  have q := Nat.mul_le_mul_left (2^(2*n)) h
  rw [← Nat.pow_add] at q
  have := Nat.pow_le_pow_right (n := 2) (by decide) (by omega : 18*n+53 ≤ 2*n+(18*n+53+1))
  apply Nat.le_trans _ (Nat.pow_le_pow_right (n := 2) (by decide)
    (show 2*n+(18*n+53+1)+1 ≤ 30*(n+2)^1 by rw [Nat.pow_one]; omega))
  rw [Nat.pow_succ]
  unfold SATAdapterNext.cost SATSizeClock.budget
  omega

end ATL.Complexity.SATAdapterClock
