import ATL.Complexity.SparseSelf

/-! A direct output bit bound, separate from the machine clock.
No factor depends on the largest binary identifier or on the number
of available actions in a model. -/
namespace ATL.Complexity.Sparse
open Encoding SingleArena Block.Paper
variable {k : Nat}

theorem lower (f : Expr (Fin k) Nat) : nodes f ≤ cost f := by
  induction f <;> simp only [nodes,cost] <;> omega

theorem upper (g : Expr (Fin k) (Fin 1)) :
    cost (firstName g) ≤ (9+2*k)*nodes g := by
  unfold firstName
  induction g with
  | atom i =>
    rw [show i = 0 by omega,rename,cost,nodes]
    have e : ((0:Fin 1).val+1).log2 = 0 := by decide
    rw [e,Nat.mul_one]
    omega
  | _ => simp only [nodes,cost,rename,Nat.mul_add,Nat.mul_one] <;> omega

def cap (n : Nat) := 3*((2*(n+4)+21)*(5*n)+26*(n+4)+59)

theorem monotone {n m : Nat} (h : n ≤ m) : cap n ≤ cap m := by
  unfold cap
  apply Nat.mul_le_mul_left
  apply Nat.add_le_add_right
  exact Nat.add_le_add (Nat.mul_le_mul (by omega) (by omega)) (by omega)

noncomputable def target (f : Expr (Fin k) Nat) := firstName (image f)

theorem targetSpec (f : Expr (Fin k) Nat) :
    (∀ a, uses a (target f) ↔ a = 0) ∧ SingleLiteral.mentions (target f) = SingleLiteral.mentions f ∧
    nodes (target f) ≤ cap (nodes f) := by
  refine ⟨fun a => ?_,?_,?_⟩
  · rw [target,unchanged,and_iff_left (show ¬ SingleLiteral.closed (image f) from SingleLiteral.occurs _)]
  · rw [target,firstName,mentions,support]
  · rw [target,firstName,rename_nodes]
    exact size f

def bound (k n : Nat) := k+1+(9+2*k)*cap n

theorem bitsBound (f : Expr (Fin k) Nat) :
    (inputWord (target f)).length ≤ bound k (inputWord f).length := by
  rw [length,length]
  exact Nat.add_le_add_left (Nat.le_trans (upper (image f)) (Nat.mul_le_mul_left _
    (Nat.le_trans (size f) (monotone (Nat.le_trans (lower f) (by omega)))))) _

theorem uniform (f : Expr (Fin k) Nat) :
    (inputWord (target f)).length ≤ bound (inputWord f).length (inputWord f).length := by
  apply Nat.le_trans (bitsBound f)
  unfold bound
  have b : k ≤ (inputWord f).length := by rw [length]; omega
  exact Nat.add_le_add (by omega) (Nat.mul_le_mul_right _ (by omega))

end ATL.Complexity.Sparse
