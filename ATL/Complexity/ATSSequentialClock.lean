import ATL.Complexity.ATSSequential

/-! A single polynomial horizon for all rounds. Both exponent
parameters are independent constants of the verifier. -/
namespace ATL.Complexity.ATSSequential

def exponent (s k d : Nat) := (s+k+3)*(d+1)

theorem padded (s k N : Nat) :
    2*N+1+((N+2)^s+(N+2)^s+(N+2)^k)+2 ≤ (N+2)^(s+k+3) := by
  let t := (N+2)^(s+k)
  have a : (N+2)^s ≤ t := Nat.pow_le_pow_right (by omega) (by omega)
  have b : (N+2)^k ≤ t := Nat.pow_le_pow_right (by omega) (by omega)
  have c : 1 ≤ t := Nat.one_le_pow _ _ (by omega)
  have d : 2*N+6 ≤ (N+2)^3 := by
    rw [Nat.pow_succ,Nat.pow_two]
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc]
    omega
  have e : 2*N+3 ≤ t*(2*N+3) := Nat.le_mul_of_pos_left _ c
  rw [Nat.pow_add (N+2) (s+k)]
  apply Nat.le_trans _ (Nat.mul_le_mul_left t d)
  rw [show 2*N+6 = 2*N+3+3 by omega,Nat.mul_add t (2*N+3)]
  omega

theorem horizon (s k d N : Nat) :
    let l := 2*N+1+((N+2)^s+(N+2)^s+(N+2)^k)
    let H := (N+2)^exponent s k d
    l ≤ H ∧ (l+2)^d ≤ H := by
  dsimp only [exponent]
  rw [Nat.pow_mul]
  have h := padded s k N
  exact ⟨Nat.le_trans (by omega : 2*N+1+((N+2)^s+(N+2)^s+(N+2)^k) ≤ (N+2)^(s+k+3))
      (Nat.le_self_pow (Nat.succ_ne_zero d) _),
    Nat.le_trans (Nat.pow_le_pow_left h d)
      (Nat.pow_le_pow_right (Nat.pow_pos (by omega)) (Nat.le_succ d))⟩

end ATL.Complexity.ATSSequential
