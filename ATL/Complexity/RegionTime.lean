import ATL.Complexity.RegionDispatch

/-! Transfer local polynomial budgets to the binary input language.
Include the initial encoding sweep, validation, indexing and readout. -/
namespace ATL.Complexity.RegionTime
open Encoding IndexedDecision RegionDriver

variable {n : Nat} {M : Machine n RegionBuffer.width} {P : Policy}
def time (c d N : Nat) := 2*N+2+cost N (c*(N+2)^d)

theorem bound (c d N : Nat) :
    time c d N ≤ (224*3^6+c+25)*(N+2)^(max 6 (d+1)) := by
  have a := IndexedBudget.bound N c d
  have g : (N+2)^1 ≤ (N+2)^(max 6 (d+1)) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  rw [Nat.pow_one] at g
  unfold time
  rw [Nat.add_mul _ 25]
  rw [Nat.add_mul _ 23] at a
  omega

theorem membership (c d : Nat) (ops : ∀ x, Local M x (P x) (c*((encodeGame x).length+2)^d))
    (L : Word → Prop) (eq : ∀ w, answer P w = true ↔ L w) : InP L := by
  have result : DTime (time c d) L := by
    refine ⟨_,_,RegionDecision.machine M,fun w => ?_⟩
    obtain ⟨t,l,p⟩ := RegionDecision.total (B := fun N => c*(N+2)^d) (P := P) ops w
    exact ⟨t,l,_,p,eq w⟩
  exact InP.of_bound result _ _ (bound c d)

end ATL.Complexity.RegionTime
