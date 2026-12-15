import ATL.Complexity.IndexedDecision

/-! The physical time includes the validator even on legal words.
For cubic handlers the sextic preparation and validation bounds dominate. -/
namespace ATL.Complexity.IndexedBudget
open Encoding IndexedDecision IndexedLoop

theorem bound (N c d : Nat) :
    cost N (c*(N+2)^d) ≤ (224*3^6+c+23)*(N+2)^(max 6 (d+1)) := by
  let k := N+2
  let e := max 6 (d+1)
  have rise (i : Nat) (le : i ≤ e) : k^i ≤ k^e :=
    Nat.pow_le_pow_right (by unfold k; omega) le
  have a : (N+5)^6 ≤ (3*k)^6 := Nat.pow_le_pow_left (by unfold k; omega) _
  rw [Nat.mul_pow] at a
  have f := Nat.le_trans a (Nat.mul_le_mul_left _ (rise 6 (Nat.le_max_left ..)))
  have g : N*(c*k^d) ≤ c*k^e := by
    rw [Nat.mul_left_comm,Nat.mul_comm N]
    apply Nat.mul_le_mul_left
    apply Nat.le_trans _ (rise (d+1) (Nat.le_max_right ..))
    rw [Nat.pow_succ]
    exact Nat.mul_le_mul_left _ (by unfold k; omega)
  have h := rise 1 (by unfold e; omega)
  have j := rise 2 (by unfold e; omega)
  rw [Nat.pow_one] at h
  unfold k e at *
  rw [cost,budget,WordValidator.time,Nat.add_mul,Nat.add_mul]
  omega

variable {n : Nat} {M : Machine n 45} {P : Policy}

theorem time (c d : Nat) (ops : ∀ x, Local M x (P x) (c*((encodeGame x).length+2)^d)) :
    DTime (fun N => cost N (c*(N+2)^d)) (fun w => answer P w = true) := by
  refine ⟨_,_,machine M,fun w => ?_⟩
  obtain ⟨t,l,p⟩ := total (B := fun N => c*(N+2)^d) (P := P) ops w
  exact ⟨t,l,_,p,Iff.rfl⟩

theorem membership (c d : Nat) (ops : ∀ x, Local M x (P x) (c*((encodeGame x).length+2)^d)) :
    InP (fun w => answer P w = true) :=
  InP.of_bound (time (P := P) c d ops) _ _ (fun N => bound N c d)

end ATL.Complexity.IndexedBudget
