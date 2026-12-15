import ATL.Complexity.WidthEntry
import ATL.Complexity.IndexOrder

/-! A second pass over the unary field. One flag remembers whether the
less significant suffix of the index was at most the corresponding suffix
of the upper bound. A processed tag is immediately restored. -/
namespace ATL.Complexity.CompareControl
open Encoding TapeView TickPath WidthControl WidthPass

abbrev State := Fin 42
def ctl (ok : Bool) (p : Fin 21) : State :=
  ⟨(if ok then 21 else 0)+p.val,by split <;> omega⟩

def issue (ok : Bool) (p : Fin 21) (x : Cell3) (dir : Motion) : Instruction 42 3 :=
  ⟨ctl ok p,x,dir⟩

def seekAt (odd more : Bool) : Fin 21 :=
  if more then (if odd then 11 else 10) else (if odd then 9 else 8)

def popAt (odd more : Bool) : Fin 21 :=
  if more then (if odd then 15 else 14) else (if odd then 13 else 12)

def find (ok odd more : Bool) (x : Cell3) :=
  match x with
  | .work _ => issue ok (seekAt odd more) x .right
  | _ => issue ok (popAt odd more) x .left

def pop (ok odd more : Bool) (x : Cell3) :=
  let b := x == tag true
  issue (IndexOrder.update ok odd b) (if more then 16 else 17) (.input b) .left

def half (ok odd more : Bool) (x : Cell3) :=
  match x with
  | .input false => issue ok (seekAt odd more) zero .right
  | _ =>
    let cmd := divide odd more x
    issue ok ⟨cmd.target.val,by omega⟩ cmd.write cmd.move

def command (ok : Bool) (p : Nat) (x : Cell3) : Instruction 42 3 :=
  match p with
  | 0 => issue ok 1 x .left
  | 1 => issue ok 2 x .left
  | 2 => if x == zero then issue ok 3 x .right else issue ok 2 x .left
  | 3 => issue ok 4 x .right
  | 4 => half ok false false x
  | 5 => half ok true false x
  | 6 => half ok false true x
  | 7 => half ok true true x
  | 8 => find ok false false x
  | 9 => find ok true false x
  | 10 => find ok false true x
  | 11 => find ok true true x
  | 12 => pop ok false false x
  | 13 => pop ok true false x
  | 14 => pop ok false true x
  | 15 => pop ok true true x
  | 16 => if x == zero then issue ok 2 x .left else issue ok 16 x .left
  | 17 => issue ok 18 x .left
  | 18 => if x == zero then issue ok 19 x .right else issue ok 18 one .left
  | _ => if x == zero then issue ok 20 x .right else issue ok 19 x .right

def compareTM : Machine 42 3 where
  start := ctl true 0
  answer p := if p.val%21 = 20 then some (decide (21 ≤ p.val)) else none
  transition p := command (decide (21 ≤ p.val)) (p.val%21)

theorem cmd (ok : Bool) (p : Fin 21) (x : Cell3) :
    compareTM.transition (ctl ok p) x = command ok p.val x := by
  have lt := p.isLt
  cases ok <;> simp [compareTM,ctl,Nat.mod_eq_of_lt lt,Nat.not_le.mpr lt]

theorem live (ok : Bool) (p : Fin 21) (lt : p.val < 20) :
    compareTM.answer (ctl ok p) = none := by
  cases ok <;> simp [compareTM,ctl,Nat.mod_eq_of_lt p.isLt,show p.val ≠ 20 by omega]

theorem exit (ok : Bool) : compareTM.answer (ctl ok 20) = some ok := by cases ok <;> rfl

def mode (m : Nat) : Fin 21 := ⟨(phase m).val,by omega⟩

theorem mode_live (ok : Bool) (m : Nat) : compareTM.answer (ctl ok (mode m)) = none :=
  live _ _ (by unfold mode; dsimp; omega)

theorem digit_cmd (ok : Bool) (m : Nat) (b : Bool) :
    compareTM.transition (ctl ok (mode m)) (liveBit b) =
      issue ok (mode (m+b.toNat)) (liveBit (b && (m%2 == 1))) .right := by
  rw [cmd]
  have e : m%2 = 0 ∨ m%2 = 1 := by omega
  cases b <;> rcases e with e | e <;> simp [mode,phase,e] <;> repeat' first | rfl | omega | split

theorem end_cmd (ok : Bool) (m : Nat) :
    compareTM.transition (ctl ok (mode m)) zero =
      issue ok (seekAt (m%2 == 1) (decide (2 ≤ m))) zero .right := by
  rw [cmd]
  by_cases h : 2 ≤ m
  · have e : m%2 = 0 ∨ m%2 = 1 := by omega
    rcases e with e | e <;> simp [mode,phase,h,e,show m ≠ 1 by omega,show m ≠ 0 by omega] <;> rfl
  · rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl <;> rfl

end ATL.Complexity.CompareControl
