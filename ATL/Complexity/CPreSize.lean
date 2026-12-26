import ATL.Complexity.CPreRaw

/-! Explicit bounds on the full formula tree. No sharing, precomputed
mask, or constant bound on the number of agents is needed. -/
namespace ATL.CPreCircuit
open Encoding

theorem level {N n v c d : Nat} (h : n ≤ N) (b : v ≤ c * (N+1)^d) :
    n*v+1 ≤ (c+1) * (N+1)^(d+1) := by
  have a := Nat.mul_le_mul (Nat.le.step h) b
  rw [Nat.mul_comm (N+1),Nat.mul_assoc,← Nat.pow_succ] at a
  rw [Nat.succ_mul]
  exact Nat.add_le_add a (Nat.pow_pos (by omega))

theorem raised (N d : Nat) : (N+1)^d ≤ (N+1)^(d+1) :=
  Nat.pow_le_pow_right (by omega) (by omega)

theorem checked_bound {N k q p : Nat} (hp : 0 < p) (h : rawLength k q p ≤ N) :
    checkedSize k q p ≤ 12*(N+1)^4 := by
  obtain ⟨a,b,c,u⟩ := rawLength_bounds k q p hp
  have states : q ≤ N := by omega
  have profiles : p^k ≤ N := by omega
  have e : (N+1)^1 ≤ (N+1)^2 := raised N 1
  rw [Nat.pow_one] at e
  have g : (N+1)^2 ≤ (N+1)^3 := raised N 2
  have j : (N+1)^3 ≤ (N+1)^4 := raised N 3
  have legal : validSize k q p ≤ 3*(N+1)^3 :=
    level (c := 2) (d := 2) profiles (level (c := 1) (d := 1) states
      (by rw [Nat.pow_one,Nat.one_mul]; omega))
  have ok : hitSize q ≤ 4*(N+1)^2 :=
    level (c := 3) (d := 1) states (by rw [Nat.pow_one]; omega)
  have f : forceSize k q p ≤ 8*(N+1)^4 :=
    level (c := 7) (d := 3) profiles (level (c := 6) (d := 2) profiles (by omega))
  unfold checkedSize
  omega

theorem dimension_bound (k q p : Nat) (hp : 0 < p) :
    (checked k q hp).Fits (rawLength k q p) 8 (12 * (rawLength k q p+1)^4) :=
  (checked_fits hp k q).weaken (Nat.le_refl _) (Nat.le_refl _)
    (checked_bound hp (Nat.le_refl _))

end ATL.CPreCircuit
