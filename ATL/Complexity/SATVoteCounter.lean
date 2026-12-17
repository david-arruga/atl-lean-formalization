import ATL.Complexity.SATVoteOrder
import ATL.Complexity.SATMaskLoop

/-! Restoring register loop. A visitor handles the range check and
the application-specific action on the right strip. -/
namespace ATL.Complexity.SATVoteCounter
open Encoding SATVoteOrder SATMaskCounter SATMaskLoop SATMaskTrace DecisionLink DecisionCycle

def guarded {α : Type} (q : Nat) (step : α → Nat → α) (r : α) (w : Word) :=
  let i := IndexOrder.value w
  if i < q then step r i else r

theorem fold {α : Type} (q : Nat) (step : α → Nat → α) (r : α) :
    (SATChoices.masks (indexWidth q)).foldl (guarded q step) r =
      (List.finRange q).foldl (fun a i => step a i.val) r := by
  have e := congrArg (fun l : List Nat => l.foldl step r) (trim q _ (indexWidth_fits q))
  unfold guarded
  simpa only [List.foldl_filter,List.foldl_map,decide_eq_true_eq] using e

theorem run {m : Nat} (M : Machine m 0) (l r : Strip) (q C : Nat) (h : 0 < q)
    (step : Strip → Nat → Strip)
    (visit : Visits M l (indexWidth q) C (guarded q step)) :
    ∃ t, t+1 ≤ 2*q*(C+2*indexWidth q+5) ∧ Call (loop M machine) l.length
      (frame l r (zero (indexWidth q))) t true l.length
      (frame l ((List.finRange q).foldl (fun a i => step a i.val) r) (zero (indexWidth q))) := by
  obtain ⟨t,le,path⟩ := enumerate M l _ C _ visit r
  rw [fold] at path
  exact ⟨t,Nat.le_trans le (Nat.mul_le_mul_right _ (overhead q h)),path⟩

theorem all_fold {α : Type} (xs : List α) (test : α → Bool) (b : Bool) :
    xs.foldl (fun a i => a && test i) b = (b && xs.all test) := by
  induction xs generalizing b with
  | nil => simp
  | cons i xs ih => rw [List.foldl_cons,ih,List.all_cons,Bool.and_assoc]

open SATVoteSearch SATVoteDigits in
theorem profiles (n : Nat) (ss parent : List Word) (rows : List (List Word)) :
    let k := ss.length+ss.length+1
    let q := k^n
    (SATChoices.masks (indexWidth q)).foldl
      (guarded q (fun a i => a && child n ss parent rows (digits k n i))) true =
        scan n ss.length ss parent rows := by
  dsimp only
  rw [fold,all_fold,Bool.true_and]
  rfl

end ATL.Complexity.SATVoteCounter
