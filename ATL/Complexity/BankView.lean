import ATL.Complexity.RowBank

/-! A finite window with n spare blanks and j occupied cells.
Changing n while translating the window does not change the tape. -/
namespace ATL.Complexity.BankView
open Encoding TapeView RowBank

abbrev Cell := Symbol 9
abbrev Strip := Cells 9
abbrev unitCell : Cell := .work 8
def units (j : Nat) : Strip := List.replicate j unitCell
def blanks (n : Nat) : Strip := List.replicate n .blank
def leftPart (n j : Nat) (u : Word) : Strip := (raw 9 u).reverse ++ (units j ++ blanks n)
def suffix (w : Word) : Strip := raw 9 w ++ [.blank]

theorem units_succ (j : Nat) : units (j+1) = unitCell :: units j := List.replicate_succ
theorem blanks_succ (n : Nat) : blanks (n+1) = .blank :: blanks n := List.replicate_succ

theorem occupied (j : Nat) (w : Word) (i : Int) :
    tape (units j ++ suffix w) (i+j) = supplied j w i := by
  by_cases neg : i < 0
  · rw [supplied]
    by_cases h : -(j : Int) ≤ i
    · rw [if_pos ⟨h,neg⟩,tape,if_neg (by omega),List.getElem?_append_left (by simp [units]; omega)]
      simp [units,show (i+j).toNat < j by omega,unitCell]
    · rw [if_neg (by omega),tape,if_pos (by omega),Machine.initialTape_blank _ _ (Or.inl neg)]
  have t := congrFun (TapeSweep.pad (a := 9) w) i
  rw [supplied,if_neg (by omega),← t]
  unfold tape
  rw [if_neg (by omega),if_neg neg,List.getElem?_append_right (by simp [units]; omega),
    show (units j).length = j by simp [units],show (i+j).toNat-j = i.toNat by omega]
  rfl

theorem padded (n : Nat) (s : Strip) (i : Int) :
    tape (blanks n ++ s) (i+n) = tape s i := by
  induction n with
  | zero => simp [blanks]
  | succ n ih =>
    rw [blanks_succ,List.cons_append,Int.natCast_add,Int.natCast_one,← Int.add_assoc]
    rw [← ih]
    unfold tape
    by_cases h : i+n < 0
    · rw [if_pos h]
      split
      · rfl
      · rw [show (i+n+1).toNat = 0 by omega]; rfl
    · rw [if_neg h,if_neg (by omega),show (i+n+1).toNat = (i+n).toNat+1 by omega]
      rfl

theorem cursor {m : Nat} (p : Fin m) (n j : Nat) (u w : Word) :
    TapeShift.shift (n+j : Nat) (view p (leftPart n j u) (suffix w)) =
      ⟨p,u.length,supplied j (u ++ w)⟩ := by
  have e : (leftPart n j u).reverse ++ suffix w = blanks n ++ (units j ++ suffix (u ++ w)) := by
    simp [leftPart,suffix,raw,blanks,units]
  simp only [TapeShift.shift,view,e]
  congr 1
  · simp only [leftPart,List.length_append,List.length_reverse,raw,List.length_map,units,
      blanks,List.length_replicate]
    omega
  · funext i
    rw [show i+((n+j : Nat) : Int) = i+j+n by omega,padded,occupied]

end ATL.Complexity.BankView
