import ATL.Complexity.HardBits
import ATL.Complexity.ClaimIndex

/-! Address arithmetic agrees with the existing circular simulation,
including both sides of the wraparound and the zero-width clock. -/
namespace ATL.Complexity.HardAddress
open Circular HardBits

abbrev Tag := ClaimGame.Branch

def offset {H : Nat} (i : Index H) : Tag → Index H
  | .left => Circular.left i
  | .center => i
  | .right => Circular.right i

def bit (x j : Nat) : Tag → Bool
  | .left => x.testBit j ^^ lower x j false
  | .center => x.testBit j
  | .right => x.testBit j ^^ lower x j true

theorem fits (d : Nat) (i : Index (horizon d)) : i.val < 2^(d+2) := by
  rw [← width_clock]
  exact i.isLt

theorem correct (d : Nat) (i : Index (horizon d)) (j : Nat) (lt : j < d+2) (t : Tag) :
    (offset i t).val.testBit j = bit i.val j t := by
  cases t with
  | center => rfl
  | left =>
    rw [offset,left_val,bit]
    split
    · rename_i h
      rw [h,horizon,width_clock]
      simp [lt,lower]
    · exact decrement _ _ (by omega)
  | right =>
    rw [offset,right_val,bit,← increment]
    split
    · rename_i h
      rw [h,horizon,width_clock]
      simp [show d+2 ≠ j by omega]
    · rfl

theorem represent (f : Nat → Prop) (d : Nat) :
    ∃ x < 2^d, ∀ j < d, (x.testBit j = true ↔ f j) := by
  induction d with
  | zero => exact ⟨0,by decide,by intros; omega⟩
  | succ d ih =>
    obtain ⟨x,hx,h⟩ := ih
    by_cases b : f d
    · refine ⟨2^d+x,by rw [Nat.pow_succ]; omega,?_⟩
      intro j lt
      by_cases eq : j = d
      · subst j
        simp [Nat.testBit_two_pow_add_eq,Nat.testBit_lt_two_pow hx,b]
      · rw [Nat.testBit_two_pow_add_gt (by omega : j < d)]
        exact h j (by omega)
    · refine ⟨x,by rw [Nat.pow_succ]; omega,?_⟩
      intro j lt
      by_cases eq : j = d
      · subst j; simp [Nat.testBit_lt_two_pow hx,b]
      · exact h j (by omega)

end ATL.Complexity.HardAddress
