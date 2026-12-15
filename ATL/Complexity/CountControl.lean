import ATL.Complexity.TapeShift
import ATL.Complexity.WidthEntry

/-! Reuse a positive unary header as a loop counter. Mask mode consumes
one bit per atom. Menu mode consumes one positive unary field per player.
The rightmost remaining unit is crossed out after a successful item. -/
namespace ATL.Complexity.CountControl
open Encoding WidthControl WidthPass WidthReturn TapeView

abbrev State := Fin 11
abbrev spent : Cell3 := .work 0

def beginItem (menus : Bool) (x : Cell3) : Instruction 11 3 :=
  match x with
  | .input b =>
    if menus then
      if b then ⟨1,x,.right⟩ else ⟨10,x,.stay⟩
    else ⟨2,tag b,.left⟩
  | _ => ⟨10,x,.stay⟩

def resume (last : Bool) (x : Cell3) : Instruction 11 3 :=
  match x with
  | .work a =>
    if a == 0 then ⟨if last then 8 else 7,if last then one else spent,.right⟩
    else ⟨if last then 9 else 0,.input (a == 2),.right⟩
  | _ => ⟨if last then 8 else 7,x,.right⟩

def machine (menus : Bool) : Machine 11 3 where
  start := 0
  answer p := if p.val < 9 then none else some (p == 9)
  transition p x :=
    match p.val with
    | 0 => beginItem menus x
    | 1 =>
      match x with
      | .input true => ⟨1,x,.right⟩
      | .input false => ⟨2,tag false,.left⟩
      | _ => ⟨10,x,.stay⟩
    | 2 => if x == .blank then ⟨if menus then 4 else 3,x,.right⟩ else ⟨2,x,.left⟩
    | 3 => if x == zero then ⟨4,x,.right⟩ else ⟨3,x,.right⟩
    | 4 => if x == one then ⟨4,x,.right⟩ else ⟨5,x,.left⟩
    | 5 => ⟨6,spent,.left⟩
    | 6 => if x == one then ⟨7,x,.right⟩ else ⟨8,x,.right⟩
    | 7 => resume false x
    | _ => resume true x

def lead (menus : Bool) (k : Nat) : Word :=
  if menus then [] else plain k ++ [false]

def guard (menus : Bool) (k : Nat) : Strip := (raw 3 (lead menus k)).reverse ++ [.blank]

def used (j : Nat) : Strip := List.replicate j spent
def units (d : Nat) : Strip := raw 3 (plain d)

def rest (j : Nat) (g : Word) : Strip := used j ++ zero :: raw 3 g

def leftSide (m : Bool) (k d j : Nat) (g : Word) : Strip :=
  (rest j g).reverse ++ ((units d).reverse ++ guard m k)

def cursor (m : Bool) (k d j : Nat) (g w : Word) :=
  view (0 : State) (leftSide m k d j g) (suffixCells w)

def tagged (m : Bool) (k d j : Nat) (g : Word) (b : Bool) (w : Word) :=
  TapeSweep.prev (2 : State) (leftSide m k d j g) (tag b :: suffixCells w)

theorem units_succ (n : Nat) : units (n+1) = one :: units n := by
  simp [units,raw,plain,List.replicate_succ,one]

theorem units_rev (n : Nat) : (units n).reverse = units n := by
  simp [units,raw,plain]

theorem used_succ (n : Nat) : used (n+1) = spent :: used n := List.replicate_succ

theorem units_add (n j : Nat) : units (n+j) = units n ++ units j := by
  induction n with
  | zero => simp [units,raw,plain]
  | succ n ih => rw [Nat.succ_add,units_succ,units_succ,ih,List.cons_append]

theorem extend (m : Bool) (k d j : Nat) (g u : Word) :
    leftSide m k d j (g ++ u) = (raw 3 u).reverse ++ leftSide m k d j g := by
  simp [leftSide,rest,raw,List.append_assoc]

end ATL.Complexity.CountControl
