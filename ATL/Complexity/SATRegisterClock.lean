import ATL.Complexity.SATRegisterTeams

/-! Explicit polynomial clocks for the register operations and the
two nested quantifiers. All costs count machine transitions. -/
namespace ATL.Complexity.SATRegisterClock
open SATRegisterTeams

theorem grow (n k : Nat) (h : 0 < k) : n+5 ≤ (n+5)^k :=
  by simpa using Nat.pow_le_pow_right (n := n+5) (by omega) h

theorem scale (n k c t : Nat) (h : t ≤ c*(n+5)^k) :
    (n+1)*t ≤ c*(n+5)^(k+1) := by
  rw [Nat.pow_succ,← Nat.mul_assoc,Nat.mul_comm (n+1)]
  exact Nat.mul_le_mul h (by omega)

theorem locate (n : Nat) : SATRegisterFind.cost n ≤ 34003*(n+5)^9 := by
  have eq := SATRegisterEqual.bound n
  have low : SATRegisterLoop.price n ≤ (n+1)*SATRegisterLoop.price n := Nat.le_mul_of_pos_left (SATRegisterLoop.price n) (Nat.succ_pos n)
  have p : SATRegisterFind.price n ≤ 34002*(n+5)^8 := by
    have := grow n 8 (by decide)
    unfold SATRegisterFind.price
    have expanded := eq
    unfold SATRegisterEqual.budget at expanded
    unfold SATRegisterLoop.price at low expanded
    omega
  have a := scale _ _ _ _ p
  simp only [Nat.reduceAdd] at *
  have := grow n 9 (by decide)
  unfold SATRegisterFind.cost
  omega

theorem bit (n : Nat) : SATRegisterBit.clock n ≤ 16*(n+5)^2 := by
  have a := scale n 1 8 (8*n+39) (by rw [Nat.pow_one]; omega)
  simp only [Nat.reduceAdd] at *
  have := grow n 2 (by decide)
  unfold SATRegisterBit.clock
  omega

theorem players (n c : Nat) :
    SATPlayerAll.clock n c ≤ 60*(n+5)^3+(n+1)*c := by
  have p : SATPlayerAll.price n c ≤ 50*(n+5)^2+c := by
    have := bit n
    have := grow n 2 (by decide)
    unfold SATPlayerAll.price; omega
  have a := Nat.mul_le_mul_left (n+1) p
  rw [Nat.mul_add] at a
  have b := scale n 2 50 _ (Nat.le_refl _)
  simp only [Nat.reduceAdd] at *
  have := grow n 3 (by decide)
  unfold SATPlayerAll.clock
  omega

theorem slots (n c : Nat) :
    SATRegisterAll.clock n c ≤ 34020*(n+5)^10+(n+1)*c := by
  have p : SATRegisterVisit.price n c ≤ 34010*(n+5)^9+c := by
    have := locate n
    have := grow n 9 (by decide)
    unfold SATRegisterVisit.price; omega
  have a := Nat.mul_le_mul_left (n+1) p
  rw [Nat.mul_add] at a
  have b := scale n 9 34010 _ (Nat.le_refl _)
  simp only [Nat.reduceAdd] at *
  have := grow n 10 (by decide)
  unfold SATRegisterAll.clock
  omega

theorem teams (n : Nat) : cost n ≤ 52000*(n+5)^10 := by
  have p : perTeam n ≤ 76*(n+5)^3 := by
    have := players n (SATRegisterBit.clock n)
    have := scale _ _ _ _ (bit n)
    simp only [Nat.reduceAdd] at *
    unfold perTeam; omega
  have h : SATRegisterVisit.freeCost n (perTeam n+perTeam n) ≤ 17156*(n+5)^9 := by
    have := SATRegisterEqual.bound n
    have := grow n 9 (by decide)
    have := Nat.pow_le_pow_right (n := n+5) (by omega) (by decide : 3 ≤ 9)
    have := Nat.pow_le_pow_right (n := n+5) (by omega) (by decide : 8 ≤ 9)
    unfold SATRegisterVisit.freeCost; omega
  have := scale _ _ _ _ h
  simp only [Nat.reduceAdd] at *
  have := slots n (SATRegisterVisit.freeCost n (perTeam n+perTeam n))
  unfold cost
  omega

end ATL.Complexity.SATRegisterClock
