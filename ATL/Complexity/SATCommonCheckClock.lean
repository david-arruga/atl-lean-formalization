import ATL.Complexity.SATCommonCheck

/-! Polynomial transition bound for the complete structural check. -/
namespace ATL.Complexity.SATCommonCheckClock
open SATRegisterClock

theorem seek (n : Nat) : SATLastSlot.cost n ≤ 16801*(n+5)^7 := by
  have h := SATRankGuard.bound n 0
  simp only [SATRankGuard.budget,Nat.zero_add,Nat.one_mul] at h
  unfold SATLastSlot.cost
  omega

theorem visit (n : Nat) : SATSameTeam.perSlot n ≤ 16900*(n+5)^8 := by
  have one : SATRegisterBit.clock n + SATLastBit.clock n ≤ 16834*(n+5)^7 := by
    have := seek n
    have := bit n
    have := grow n 7 (by decide)
    have := Nat.pow_le_pow_right (n := n+5) (by omega) (by decide : 2 ≤ 7)
    unfold SATLastBit.clock; omega
  have := scale _ _ _ _ one
  simp only [Nat.reduceAdd] at *
  have := players n (SATRegisterBit.clock n+SATLastBit.clock n)
  have := Nat.pow_le_pow_right (n := n+5) (by omega) (by decide : 3 ≤ 8)
  unfold SATSameTeam.perSlot; omega

theorem equal (n : Nat) : SATSameTeam.clock n ≤ 68000*(n+5)^10 := by
  have p : SATRegisterVisit.freeCost n (SATSameTeam.perSlot n) ≤ 33904*(n+5)^8 := by
    have := visit n
    have := grow n 8 (by decide)
    have := SATRegisterEqual.bound n
    unfold SATRegisterVisit.freeCost; omega
  have := scale _ _ _ _ p
  simp only [Nat.reduceAdd] at *
  have := slots n (SATRegisterVisit.freeCost n (SATSameTeam.perSlot n))
  have := Nat.pow_le_pow_right (n := n+5) (by omega) (by decide : 9 ≤ 10)
  unfold SATSameTeam.clock; omega

theorem bound (n : Nat) : SATCommonCheck.clock n ≤ 137000*(n+5)^10 := by
  have := seek n
  have := equal n
  have := teams n
  have := grow n 10 (by decide)
  have := Nat.pow_le_pow_right (n := n+5) (by omega) (by decide : 7 ≤ 10)
  unfold SATCommonCheck.clock; omega

end ATL.Complexity.SATCommonCheckClock
