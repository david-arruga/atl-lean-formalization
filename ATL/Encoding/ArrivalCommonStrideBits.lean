import ATL.Encoding.ArrivalCommonBlocks

/-! Low-end first registers of a fixed width. Overflow is dropped. The
wire interpretation below requires a bound only at the time of copying. -/
namespace ATL.Encoding.Listed.Forward.Common.Restricted.Stride
open Complexity.IndexOrder

def bit (n : Nat) := decide (n % 2 = 1)

def reg : Nat → Nat → Word
  | 0, _ => []
  | b+1, n => bit n :: reg b (n/2)

theorem length (b n : Nat) : (reg b n).length = b := by
  induction b generalizing n <;> simp [reg, *]

theorem low (n : Nat) : (bit n).toNat = n % 2 := by
  unfold bit
  by_cases h : n % 2 = 1
  · simp [h]
  · simp [show n % 2 = 0 by omega]

theorem read (b n : Nat) (h : n < 2^b) : value (reg b n).reverse = n := by
  induction b generalizing n with
  | zero => simp at h; subst n; rfl
  | succ b ih =>
    rw [Nat.pow_succ] at h
    rw [reg,List.reverse_cons,snoc,ih _ (by omega),low]
    omega

theorem wire {u : Nat} (i : Fin u) :
    (reg (indexWidth u) i.val).reverse = putIndex i [] := by
  apply Complexity.IndexOrder.unique
  · simp [length,putIndex_length]
  · rw [read _ _ (Nat.lt_of_lt_of_le i.isLt (indexWidth_fits _)),index]

/-- Emission adds one via the initial carry and masks the gap.
A jump starts without carry and uses the complete gap register. -/
def digit (send x y c : Bool) :=
  x.toNat + (if send then 0 else y.toNat) + c.toNat

def carry (send x y c : Bool) := decide (2 ≤ digit send x y c)

def plus (send c : Bool) : Word → Word → Word
  | x::a, y::g => bit (digit send x y c) :: plus send (carry send x y c) a g
  | _, _ => []

private theorem high (n : Nat) : (decide (2 ≤ n)).toNat = if 2 ≤ n then 1 else 0 := by
  by_cases h : 2 ≤ n <;> simp [h]

theorem add (b x y : Nat) (send c : Bool) :
    plus send c (reg b x) (reg b y) =
      reg b (x + (if send then 0 else y) + c.toNat) := by
  induction b generalizing x y c with
  | zero => rfl
  | succ b ih =>
    rw [reg,reg,plus,ih,reg]
    congr 1
    · unfold digit
      rw [low,low]
      have e : ∀ a b, a % 2 = b % 2 → bit a = bit b := by
        intro a b h; simp [bit,h]
      apply e
      cases send <;> simp only [Bool.false_eq_true,if_false,if_true] <;> omega
    · apply congrArg (reg b)
      unfold carry digit
      rw [low,low]
      rw [high]
      cases send <;> cases c <;> simp only [Bool.false_eq_true,if_false,if_true,
        Bool.toNat_false,Bool.toNat_true] <;> split <;> omega

end ATL.Encoding.Listed.Forward.Common.Restricted.Stride
