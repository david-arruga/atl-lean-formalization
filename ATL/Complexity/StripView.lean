import ATL.Complexity.WindowAddress

/-! Pointwise reading of the candidate and reply strips relative to the guard.
The explicit final blank agrees with infinite blank padding. -/
namespace ATL.Complexity.StripView
open Encoding TapeView FrameLayout MenuCarry DecisionLink

def view (xs : Cells 3) (ys : Word) (j : Int) : Symbol 3 :=
  if j = 0 then guardCell else if j = (xs.length : Int)+1 then stopCell else
  if 0 < j ∧ j ≤ xs.length then xs[(j-1).toNat]?.getD .blank
  else Machine.initialTape ys (j-xs.length-2)

theorem eq (xs : Cells 3) (ys : Word) (j : Int) :
    strip [] xs (raw 3 ys ++ [.blank]) j = view xs ys j := by
  simp only [strip,List.reverse_nil,List.nil_append,view,tape]
  by_cases neg : j < 0
  · simp [neg,show j ≠ 0 by omega,show j ≠ (xs.length : Int)+1 by omega,
      show ¬ 0 < j by omega,Machine.initialTape,show j-xs.length-2 < 0 by omega]
  obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ j)
  cases n with
  | zero => simp
  | succ n =>
    simp only [Int.natCast_succ,if_neg (by omega : ¬ (n : Int)+1 < 0),
      show ((n : Int)+1).toNat = n+1 by omega,List.getElem?_cons_succ,
      if_neg (by omega : (n : Int)+1 ≠ 0)]
    by_cases h : n < xs.length
    · rw [List.getElem?_append_left h,if_neg (by omega),if_pos (by omega)]
      simp
    rw [List.getElem?_append_right (by omega)]
    by_cases e : n = xs.length
    · subst n; simp
    rw [if_neg (by omega),if_neg (by omega)]
    let t := n-xs.length-1
    rw [show n-xs.length = t+1 by unfold t; omega,List.getElem?_cons_succ,
      show (n : Int)+1-xs.length-2 = t by unfold t; omega]
    by_cases lt : t < ys.length
    · rw [List.getElem?_append_left (by simp [raw,lt])]
      simp [raw,Machine.initialTape,List.getElem?_eq_getElem lt]
    rw [List.getElem?_append_right (by simp [raw]; omega)]
    simp [Machine.initialTape,List.getElem?_eq_none (by omega : ys.length ≤ t),raw]
    cases t-ys.length <;> rfl

end ATL.Complexity.StripView
