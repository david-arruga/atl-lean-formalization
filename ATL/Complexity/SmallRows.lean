import ATL.Complexity.HeaderBranch

/-! Positive state counts with a one-bit start index. The machine
recognizes 100, 1100 and 1101 and reads the indicated number of rows.
Larger games fall outside this prefix language. -/
namespace ATL.Complexity.SmallRows
open Encoding Block Skip DecisionSeq TapeReader BitDispatch HeaderBranch BitRows

abbrev no := stop 3 false
abbrev rows (two : Bool) := (repeatRows two (BitTable.states two)).2
abbrev machine := branch no (branch (branch (rows false) no)
  (branch (branch (rows true) (rows true)) no))

def stream (k p : Nat) (two : Bool) :=
  many (RowScan.row k p (BitTable.states two)) (BitTable.states two)

def parse (k p : Nat) := select (fun _ => none)
  (select (select (stream k p false) (fun _ => none))
    (select (select (stream k p true) (stream k p true)) (fun _ => none)))

def budget (n : Nat) := 32*(n+4)^2

theorem rowSpec (k p : Positive) (two : Bool) :
    Implements k p (rows two) (stream k.val p.val two) budget := by
  intro u w
  apply mono (BitRows.reads two k p u w (BitTable.states two))
  unfold budget
  rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (by cases two <;> decide)

theorem spec (k p : Positive) :
    Implements k p machine (parse k.val p.val) (fun n => 4+budget n) := by
  have a := rowSpec k p false
  have b := rowSpec k p true
  have j := HeaderBranch.reject k p budget
  have h := choice j (choice (choice a j) (choice (choice b b) j))
  intro u w
  apply mono (h u w)
  dsimp only
  omega

variable {k p : Nat} {w r : Word}

theorem patterns :
    parse k p w = some r ↔
      (∃ t, w = [true,false,false] ++ t ∧ stream k p false t = some r) ∨
      (∃ b t, w = [true,true,false,b] ++ t ∧ stream k p true t = some r) := by
  cases w with
  | nil => simp [parse,select]
  | cons a w =>
    cases a with
    | false => simp [parse,select]
    | true =>
      cases w with
      | nil => simp [parse,select]
      | cons b w =>
        cases w with
        | nil => cases b <;> simp [parse,select]
        | cons c w =>
          cases b with
          | false => cases c <;> simp [parse,select]
          | true =>
            cases w with
            | nil => cases c <;> simp [parse,select]
            | cons d w => cases c <;> cases d <;> simp [parse,select]

end ATL.Complexity.SmallRows
