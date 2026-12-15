import ATL.Complexity.BankPop

/-! Add one pending subtree on the negative side of the tape.
The tagged cursor can be on the blank after the last token. -/
namespace ATL.Complexity.BankPush
open Encoding TickPath TapeView TapeSweep BankView RowBank DecisionSeq

def machine : Machine 4 9 where
  start := 0
  answer p := if p == 3 then some true else none
  transition p x :=
    match p.val with
    | 0 => ⟨1,BankCopy.tag x,.left⟩
    | 1 => if x == .blank then ⟨2,unitCell,.right⟩ else ⟨1,x,.left⟩
    | _ =>
      match x with
      | .input _ => ⟨2,x,.right⟩
      | _ => if x == unitCell then ⟨2,x,.right⟩ else ⟨3,BankCopy.recover x,.stay⟩

theorem rewind (j : Nat) (u w : Word) :
    Path machine (view 0 (leftPart 1 j u) (suffix w)) (1+u.length+j)
      (view 1 [] (.blank :: (units j ++ BankPop.data u w))) := by
  have a : Path machine (view 0 (leftPart 1 j u) (suffix w)) 1
      (prev 1 (leftPart 1 j u) (BankFill.tagged w)) := by
    cases w <;> exact back _ (by simp [leftPart,blanks_succ]) rfl rfl
  have b := TapeSweep.reverse u.reverse Symbol.input Symbol.input (l := units j ++ [.blank])
    (BankFill.tagged w) (by simp) (M := machine) (p := 1) rfl (by intro x; cases x <;> rfl)
  rw [List.reverse_reverse,List.length_reverse,List.map_reverse] at b
  have c := TapeSweep.reverse (List.replicate j true) (fun _ => unitCell)
    (fun _ => unitCell) (l := [.blank]) (BankPop.data u w) (by simp) (M := machine) (p := 1)
    rfl (by intro; rfl)
  simp at c
  exact join (join a b) c

theorem outward (j : Nat) (u w : Word) :
    Path machine (view 2 [unitCell] (units j ++ BankPop.data u w)) (j+u.length+1)
      (view 3 (leftPart 0 (j+1) u) (suffix w)) := by
  have a := forward (List.replicate j true) (fun _ => unitCell) (fun _ => unitCell)
    [unitCell] (BankPop.data u w) (M := machine) (p := 2) rfl (by intro; rfl)
  simp at a
  have b := forward u Symbol.input Symbol.input (units j ++ [unitCell]) (BankFill.tagged w)
    (M := machine) (p := 2) rfl (by intro; rfl)
  rw [List.map_reverse] at b
  rw [leftPart,show units (j+1) ++ blanks 0 = units j ++ [unitCell] by
    simp [units,List.replicate_succ',blanks]]
  refine join (join a b) ?_
  cases w with
  | nil => exact stay _ _ rfl rfl
  | cons c w => cases c <;> exact stay _ _ rfl rfl

theorem push (j : Nat) (u w : Word) :
    DecisionLink.Call machine u.length (supplied j (u ++ w)) (2*(j+u.length)+3)
      true u.length (supplied (j+1) (u ++ w)) := by
  have b := right [] (units j ++ BankPop.data u w) (M := machine)
    (p := 1) (q := 2) (x := .blank) (y := unitCell) rfl rfl
  have z := join (join (rewind j u w) b) (outward j u w)
  have f := TapeShift.translate ((1+j : Nat) : Int) z
  rw [cursor,show 1+j = 0+(j+1) by omega,cursor] at f
  rw [show 2*(j+u.length)+3 = 1+u.length+j+1+(j+u.length+1) by omega]
  exact ⟨3,f,rfl⟩

def add : Nat → Σ n, Machine n 9
  | 0 => ⟨_,stop 9 true⟩
  | d+1 => ⟨_,follow (add d).2 machine⟩

theorem children (d j : Nat) (u w : Word) :
    ∃ t ≤ d*(2*(j+d+u.length)+3), DecisionLink.Call (add d).2 u.length
      (supplied j (u ++ w)) t true u.length (supplied (j+d) (u ++ w)) := by
  induction d with
  | zero => exact ⟨0,Nat.zero_le _,stopped ..⟩
  | succ d ih =>
    obtain ⟨t,le,p⟩ := ih
    refine ⟨_,?_,pass p (push (j+d) u w)⟩
    rw [Nat.succ_mul d]
    exact Nat.add_le_add (Nat.le_trans le (Nat.mul_le_mul_left d (by omega))) (by omega)

end ATL.Complexity.BankPush
