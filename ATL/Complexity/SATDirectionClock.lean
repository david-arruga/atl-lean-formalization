import ATL.Complexity.SATDirectionCell

/-! Account for label queries, continuation lookup, marker lifetime,
profile enumeration and cleanup in one physical cell computation. -/
namespace ATL.Complexity.SATDirectionClock
open SATRegisterClock

theorem localCost (n : Nat) : SATLocalRead.price n ≤ 550*(n+5)^6 := by
  have := SATMembership.bound n
  have := grow n 6 (by decide)
  have := Nat.pow_le_pow_right (n := n+5) (by omega) (by decide : 5 ≤ 6)
  unfold SATLocalRead.price SATEnd.budget
  omega

theorem locate (n : Nat) : SATDirectionLocate.cost n ≤ 18000*(n+5)^8 := by
  have h : SATDirectionLocate.price n ≤ 18000*(n+5)^7 := by
    have p := SATRankGuard.bound n 0
    simp only [SATRankGuard.budget,Nat.zero_add,Nat.one_mul] at p
    have := localCost n
    have := grow n 7 (by decide)
    have := Nat.pow_le_pow_right (n := n+5) (by omega) (by decide : 6 ≤ 7)
    have := Nat.pow_le_pow_right (n := n+5) (by omega) (by decide : 5 ≤ 7)
    have := Nat.pow_le_pow_left (by omega : n ≤ n+5) 2
    have := Nat.pow_le_pow_right (n := n+5) (by omega) (by decide : 2 ≤ 7)
    unfold SATDirectionLocate.price SATDirectionCompare.cost SATEntryTest.bound
    omega
  exact scale _ _ _ _ h

theorem visit (n : Nat) : SATDirectionVisit.cost n + 4*n+7 ≤ 2^(18*n+54) := by
  have := SATAdapterClock.guard n
  have := SATAdapterClock.scan n
  have := grow n 10 (by decide)
  have := Nat.pow_le_pow_right (n := n+5) (by omega) (by decide : 8 ≤ 10)
  have := Nat.le_trans (SATBoundedClock.poly n) (Nat.pow_le_pow_right (n := 2)
    (by decide) (by omega : 10*n+48 ≤ 18*n+53))
  rw [show 18*n+54 = 18*n+53+1 by omega,Nat.pow_succ]
  unfold SATDirectionVisit.cost
  omega

theorem bound (n : Nat) : SATDirectionCell.cost n ≤ 2^(20*n+55) := by
  have h := Nat.mul_le_mul_left (2^(2*n)) (visit n)
  rw [← Nat.pow_add,show 2*n+(18*n+54) = 20*n+54 by omega] at h
  have := Nat.le_trans (SATBoundedClock.poly n) (Nat.pow_le_pow_right (n := 2)
    (by decide) (by omega : 10*n+48 ≤ 20*n+54))
  have := grow n 10 (by decide)
  have := localCost n
  have := locate n
  have := Nat.pow_le_pow_right (n := n+5) (by omega) (by decide : 8 ≤ 10)
  have := Nat.pow_le_pow_right (n := n+5) (by omega) (by decide : 6 ≤ 10)
  unfold SATDirectionCell.cost SATDirectionRun.cost SATDirectionSource.cost
    SATDirectionAll.cost SATSizeClock.budget
  rw [show 20*n+55 = 20*n+54+1 by omega,Nat.pow_succ 2]
  omega

end ATL.Complexity.SATDirectionClock
