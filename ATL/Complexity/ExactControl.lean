import ATL.Complexity.ExactCode

/-! A rightward pass samples one column in every mask. Its return
pass commits the same keep or delete decision at all sampled cells.
The final leftward pass packs the retained bits against the origin. -/
namespace ATL.Complexity.ExactControl
open Encoding TapeView
abbrev C := Symbol 21
abbrev Strip21 := Cells 21
abbrev Q := Fin 28
abbrev Cmd := Instruction 28 21

def hole : C := .work 0
def kept (b : Bool) : C := .work (if b then 2 else 1)
def temp (b : Bool) : C := .work (if b then 4 else 3)
def tag (b : Bool) : C := BitTrack.pack true (.input b)
def save (keep b : Bool) := if keep then kept b else hole

def commit (keep : Bool) (x : C) : C :=
  if x == temp true then save keep true else if x == temp false then save keep false else x

def bit (x : C) : Bool := x == .input true || x == kept true || x == tag true

def scan (seen : Bool) (j : Fin 6) : Q := ⟨(if seen then 6 else 0)+j.val,by split <;> omega⟩
def ret (seen : Bool) : Q := if seen then 13 else 12
def carry (z : Option Bool) : Q :=
  match z with
  | none => 20
  | some b => if b then 22 else 21

def look (seen : Bool) (j : Nat) (x : C) : Cmd :=
  match j with
  | 0 => if x == .blank then ⟨ret seen,x,.left⟩
         else ⟨scan seen (if x == tag false then 1 else if x == tag true then 3 else 0),x,.right⟩
  | 1 => ⟨scan seen (if bit x then 2 else 0),x,.right⟩
  | 2 => ⟨scan seen (if bit x then 5 else 0),x,.right⟩
  | 3 => ⟨scan seen 4,x,.right⟩
  | 4 => ⟨scan seen 5,x,.right⟩
  | _ => match x with
    | .input b => ⟨scan (seen || b) 0,temp b,.right⟩
    | _ => ⟨scan seen 5,x,.right⟩

def machine : Machine 28 21 where
  start := 23
  answer q := if q == 27 then some true else none
  transition q x :=
    if q.val < 12 then look (decide (6 ≤ q.val)) (q.val % 6) x else
    match q.val with
    | 12 | 13 => if x == .blank then ⟨14,x,.right⟩ else ⟨q,commit (q == 13) x,.left⟩
    | 14 => ⟨15,x,.right⟩
    | 15 => ⟨16,x,.right⟩
    | 16 => match x with
      | .input true => ⟨scan false 0,temp true,.right⟩
      | .input false => ⟨17,x,.right⟩
      | _ => ⟨16,x,.right⟩
    | 17 => if x == .blank then ⟨18,x,.left⟩ else ⟨17,x,.right⟩
    | 18 => if x == .blank then ⟨24,x,.right⟩ else if x == hole then ⟨19,x,.right⟩
            else ⟨18,.input (bit x),.left⟩
    | 19 => if x == .blank then ⟨20,x,.left⟩ else ⟨19,x,.right⟩
    | 20 | 21 | 22 =>
      let y := if q == 20 then Symbol.blank else Symbol.input (q == 22)
      match x with
      | .input b => ⟨carry (some b),y,.left⟩
      | _ => ⟨18,y,.left⟩
    | 23 => ⟨ret false,x,.left⟩
    | 24 => ⟨25,.blank,.right⟩
    | 25 => ⟨27,.blank,.right⟩
    | _ => ⟨27,x,.stay⟩

end ATL.Complexity.ExactControl
