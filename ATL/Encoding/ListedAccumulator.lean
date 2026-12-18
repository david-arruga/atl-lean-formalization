import ATL.Complexity.IndexOrder
import ATL.Encoding.ListedPullBudget

namespace ATL.Encoding.Listed.Wire.Pull.Arithmetic
open ATL.Complexity.IndexOrder

/-- The natural value supplies the typed index. The little-endian digits
let the range check compare one pair at a time. -/
structure Acc where
  number : Nat
  digits : Word
  deriving Repr, DecidableEq

def push (x : Acc) (b : Bool) : Acc :=
  ⟨2*x.number + b.toNat,b :: x.digits⟩

def start : Acc := ⟨0,[]⟩
def accumulate (u : Word) := u.foldl push start

theorem append_bit (u : Word) (b : Bool) :
    accumulate (u ++ [b]) = push (accumulate u) b := by
  simp [accumulate]

theorem representation (u : Word) : accumulate u = ⟨value u,u.reverse⟩ := by
  induction u using snoc_induction with
  | nil => rfl
  | append_singleton v b ih =>
    rw [append_bit, ih, snoc]
    simp [push]

theorem width (u : Word) : value u < 2^u.length := by
  induction u using snoc_induction with
  | nil => decide
  | append_singleton v b ih =>
    rw [snoc,List.length_append,List.length_singleton,Nat.pow_succ]
    cases b <;> simp only [Bool.toNat_false,Bool.toNat_true] <;> omega

/-- Both the shifted intermediate and the sum fit one extra bit.
The added digit cannot propagate a carry through the higher bits. -/
theorem step_width (u : Word) (b : Bool) :
    let a := (accumulate u).number
    2*a < 2^(u.length+1) ∧ 2*a+b.toNat < 2^(u.length+1) ∧
    (2*a+b.toNat)/2 = a ∧ (2*a+b.toNat)%2 = b.toNat := by
  have := width u
  rw [representation,Nat.pow_succ]
  cases b <;> simp only [Bool.toNat_false,Bool.toNat_true] <;> omega

theorem prefix_width (q : Nat) (u v : Word) (b : Bool)
    (len : (u ++ b :: v).length = indexWidth q) :
    (accumulate u).number < 2^indexWidth q ∧
    2*(accumulate u).number < 2^indexWidth q ∧
    (push (accumulate u) b).number < 2^indexWidth q := by
  simp only [List.length_append,List.length_cons] at len
  have cap := Nat.pow_le_pow_right (n := 2) (by decide) (show u.length+1 ≤ indexWidth q by omega)
  obtain ⟨sh,ad,_⟩ := step_width u b
  simp only [push]
  omega

end ATL.Encoding.Listed.Wire.Pull.Arithmetic
