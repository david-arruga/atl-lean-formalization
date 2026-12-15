import ATL.Complexity.BankStart

/-! Prepend the temporary unary header 10 on the two negative cells,
without shifting any original bit. Restore the query cursor. -/
namespace ATL.Complexity.AuxHeader
open Encoding TickPath TapeView TapeSweep BankView DecisionLink

def add : Machine 5 9 where
  start := 0
  answer p := if p == 4 then some true else none
  transition p x :=
    match p.val with
    | 0 => ⟨1,BankCopy.tag x,.left⟩
    | 1 => if x == .blank then ⟨2,.input false,.left⟩ else ⟨1,x,.left⟩
    | 2 => ⟨3,.input true,.right⟩
    | _ =>
      match x with
      | .input _ => ⟨3,x,.right⟩
      | _ => ⟨4,BankCopy.recover x,.stay⟩

def aux : Word := [true,false]

theorem path (u w : Word) :
    Path add (view 0 (leftPart 2 0 u) (suffix w)) (2*u.length+5)
      (view 4 (raw 9 (aux ++ u)).reverse (suffix w)) := by
  have a : Path add (view 0 (leftPart 2 0 u) (suffix w)) 1
      (prev 1 (leftPart 2 0 u) (BankFill.tagged w)) := by
    cases w <;> exact back _ (by simp [leftPart,blanks_succ]) rfl rfl
  have b := TapeSweep.reverse u.reverse Symbol.input Symbol.input (l := blanks 2)
    (BankFill.tagged w) (by simp [blanks_succ]) (M := add) (p := 1) rfl (by intro x; cases x <;> rfl)
  rw [List.reverse_reverse,List.length_reverse,List.map_reverse] at b
  let r := raw 9 u ++ BankFill.tagged w
  have c := TapeView.left [] r (M := add) (p := 1) (q := 2) (x := .blank)
    (y := .input false) (z := .blank) rfl rfl
  have d := TapeView.right [] (.input false :: r) (M := add) (p := 2)
    (q := 3) (x := .blank) (y := .input true) rfl rfl
  have e := forward (false :: u) Symbol.input Symbol.input [.input true] (BankFill.tagged w)
    (M := add) (p := 3) rfl (by intro; rfl)
  rw [List.map_reverse,List.length_cons] at e
  have all := join (join (join (join a b) c) d) e
  rw [show 2*u.length+5 = 1+u.length+1+1+(u.length+1)+1 by omega,
    show (raw 9 (aux ++ u)).reverse = ((false :: u).map Symbol.input).reverse ++ [.input true] by
      simp [raw,aux]]
  refine join all ?_
  cases w with
  | nil => exact stay _ _ rfl rfl
  | cons bit w => cases bit <;> exact stay _ _ rfl rfl

theorem enter (u w : Word) :
    Call add u.length (Machine.initialTape (u ++ w)) (2*u.length+5) true u.length
      (fun i => Machine.initialTape (aux ++ (u ++ w)) (i+2)) := by
  have a := TapeShift.translate ((2+0 : Nat) : Int) (path u w)
  rw [BankView.cursor,BankStart.empty] at a
  have eq : tape ((raw 9 (aux ++ u)).reverse.reverse ++ suffix w) =
      Machine.initialTape (aux ++ (u ++ w)) := by
    rw [List.reverse_reverse,suffix,← List.append_assoc,← List.append_assoc,← TapeSweep.pad]
    simp [raw]
  simp only [TapeShift.shift,view,eq,List.length_reverse,show (raw 9 (aux ++ u)).length =
    2+u.length by simp [aux,raw]; omega] at a
  rw [show ((2+u.length : Nat) : Int)-((2+0 : Nat) : Int) = u.length by omega] at a
  exact ⟨4,a,rfl⟩

end ATL.Complexity.AuxHeader
