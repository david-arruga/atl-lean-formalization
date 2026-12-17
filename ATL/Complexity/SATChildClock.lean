import ATL.Complexity.SATChildConcrete

/-! Bound the transitions spent in child scans, excluding the external
profile generator and any work between calls. -/
namespace ATL.Complexity.SATChildClock
open Encoding SATBankRound SATChildSearch SATLive SATBankTape DecisionLink
open TypeElimination.Voting

theorem single (b r c : Nat) (h : r ≤ 2^(4*b)) :
    budget b r c ≤ 2^(8*b+5)*(c+1) := by
  let e := 2^(4*b)
  have he : 0 < e := Nat.two_pow_pos _
  have hb : b ≤ e := Nat.le_trans (by omega : b ≤ 4*b) (Nat.le_of_lt Nat.lt_two_pow_self)
  have hr : r ≤ e := h
  have large : e ≤ e*e := Nat.le_mul_of_pos_right _ he
  have small : c ≤ e*c := Nat.le_mul_of_pos_left _ he
  have le : price b r c ≤ e*c+21*e := by unfold price; omega
  have u := Nat.mul_le_mul hr le
  rw [Nat.mul_add e (e*c),← Nat.mul_assoc,Nat.mul_left_comm e 21] at u
  rw [show 8*b+5 = 4*b+4*b+5 by omega,Nat.pow_add,Nat.pow_add,
    Nat.mul_comm _ (2^5),Nat.mul_assoc (2^5),Nat.mul_succ]
  change budget b r c ≤ 32*(e*e*c+e*e)
  unfold budget
  omega

variable (x : FormulaInput) (v p d : Word) (C : Nat)
local notation "B" => List.length (encodeFormula x)

theorem all_scans (ok : Fits x v) (pos : 0 < x.players) :
    let m := (slots x.tree).length
    (m+m+1)^x.players * budget B v.length C ≤ 2^(10*B+5)*(C+1) := by
  have h := SATVoteDigits.bound ((SATInput.parse_iff (encodeFormula x) x).mpr ⟨rfl,pos⟩)
  have a : v.length ≤ 2^(4*B) := by
    rw [show v.length = _ from ok]
    exact Nat.pow_le_pow_right (by decide) (SATEnumerate.capacity x)
  rw [show 10*B+5 = 2*B+(8*B+5) by omega,Nat.pow_add,Nat.mul_assoc]
  exact Nat.mul_le_mul h (single _ _ _ a)

theorem per_profile {m : Nat} (M : Machine m SATChildView.width) (ok : Fits x v)
    (j : RootDigits x.tree)
    (test : SATChildAny.Visitor M x p v d
      (accepts x p (SATVoteDigits.values j) ∘ encode x) C) :
    let s := SATChildView.clean (atRow x p v d)
    ∃ t ≤ 2^(8*B+5)*(C+1), Call (SATChildAny.machine M) (-3) s t
      (selectChild x.tree (SATChoices.pick (TypeElimination.closure x.tree) p)
        (rows x v) j).isSome (-3) s := by
  obtain ⟨t,h,a⟩ := profile _ _ _ _ _ _ ok j test
  refine ⟨t,Nat.le_trans h (single _ _ _ ?_),a⟩
  rw [show v.length = _ from ok]
  exact Nat.pow_le_pow_right (by decide) (SATEnumerate.capacity x)

end ATL.Complexity.SATChildClock
