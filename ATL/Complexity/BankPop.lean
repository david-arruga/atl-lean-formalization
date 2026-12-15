import ATL.Complexity.BankStart

/-! Delete the leftmost occupied cell and report whether another
unit remains. The Boolean drives DecisionCycle, not game acceptance. -/
namespace ATL.Complexity.BankPop
open Encoding TickPath TapeView TapeSweep BankView RowBank

abbrev P := Fin 8
def resume (j : Nat) : P := if j = 0 then 5 else 4
def exit (j : Nat) : P := if j = 0 then 7 else 6

def machine : Machine 8 9 where
  start := 0
  answer p := if p.val < 6 then none else some (p == 6)
  transition p x :=
    match p.val with
    | 0 => ⟨1,BankCopy.tag x,.left⟩
    | 1 => if x == .blank then ⟨2,x,.right⟩ else ⟨1,x,.left⟩
    | 2 => ⟨3,.blank,.right⟩
    | 3 => ⟨if x == unitCell then 4 else 5,x,.stay⟩
    | _ =>
      match x with
      | .input _ => ⟨p,x,.right⟩
      | _ => if x == unitCell then ⟨p,x,.right⟩ else
        ⟨if p == 4 then 6 else 7,BankCopy.recover x,.stay⟩

def data (u w : Word) := raw 9 u ++ BankFill.tagged w

theorem rewind (j : Nat) (u w : Word) :
    Path machine (view 0 (leftPart 1 (j+1) u) (suffix w)) (1+u.length+(j+1))
      (view 1 [] (.blank :: (units (j+1) ++ data u w))) := by
  have a : Path machine (view 0 (leftPart 1 (j+1) u) (suffix w)) 1
      (prev 1 (leftPart 1 (j+1) u) (BankFill.tagged w)) := by
    cases w <;> exact back _ (by simp [leftPart,blanks_succ]) rfl rfl
  have b := TapeSweep.reverse u.reverse Symbol.input Symbol.input (l := units (j+1) ++ [.blank])
    (BankFill.tagged w) (by simp) (M := machine) (p := 1) rfl (by intro x; cases x <;> rfl)
  rw [List.reverse_reverse,List.length_reverse,List.map_reverse] at b
  have c := TapeSweep.reverse (List.replicate (j+1) true) (fun _ => unitCell)
    (fun _ => unitCell) (l := [.blank]) (data u w) (by simp) (M := machine) (p := 1)
    rfl (by intro; rfl)
  simp at c
  exact join (join a b) c

theorem test (j : Nat) (u w : Word) :
    Path machine (view 3 (blanks 2) (units j ++ data u w)) 1
      (view (resume j) (blanks 2) (units j ++ data u w)) := by
  cases j with
  | succ j => rw [units_succ,List.cons_append]; exact stay _ _ rfl rfl
  | zero =>
    cases u with
    | cons => exact stay _ _ rfl rfl
    | nil =>
      cases w with
      | nil => exact stay _ _ rfl rfl
      | cons b w => cases b <;> exact stay _ _ rfl rfl

theorem outward (j : Nat) (u w : Word) :
    Path machine (view (resume j) (blanks 2) (units j ++ data u w)) (j+u.length+1)
      (view (exit j) (leftPart 2 j u) (suffix w)) := by
  have a := forward (List.replicate j true) (fun _ => unitCell) (fun _ => unitCell)
    (blanks 2) (data u w) (M := machine) (p := resume j)
    (by cases j <;> rfl) (by intro; cases j <;> rfl)
  simp at a
  have b := forward u Symbol.input Symbol.input (units j ++ blanks 2) (BankFill.tagged w)
    (M := machine) (p := resume j) (by cases j <;> rfl) (by intro; cases j <;> rfl)
  rw [List.map_reverse] at b
  refine join (join a b) ?_
  cases w with
  | nil => cases j <;> exact stay _ _ rfl rfl
  | cons c w => cases j <;> cases c <;> exact stay _ _ rfl rfl

def ticks (j n : Nat) := 2*(j+n)+6

theorem pop (j : Nat) (u w : Word) :
    DecisionLink.Call machine u.length (supplied (j+1) (u ++ w))
      (ticks j u.length) (decide (0 < j)) u.length (supplied j (u ++ w)) := by
  have b := right [] (units (j+1) ++ data u w) (M := machine)
    (p := 1) (q := 2) (x := .blank) (y := .blank) rfl rfl
  have c := right [.blank] (units j ++ data u w) (M := machine)
    (p := 2) (q := 3) (x := unitCell) (y := .blank) rfl rfl
  have a := join (rewind j u w) b
  rw [units_succ,List.cons_append] at a
  have z := join (join (join a c) (test j u w)) (outward j u w)
  have f := TapeShift.translate ((1+(j+1) : Nat) : Int) z
  rw [cursor,show 1+(j+1) = 2+j by omega,cursor] at f
  rw [show ticks j u.length = 1+u.length+(j+1)+1+1+1+(j+u.length+1) by unfold ticks; omega]
  exact ⟨exit j,f,by cases j <;> rfl⟩

end ATL.Complexity.BankPop
