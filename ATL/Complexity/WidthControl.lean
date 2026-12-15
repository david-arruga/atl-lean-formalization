import ATL.Complexity.TapeSweep

/-! A destructive halving pass on sparse unary data. The first state
count digit is reserved, so the active count starts at q-1. -/
namespace ATL.Complexity.WidthControl
open Encoding TapeView TickPath

abbrev Cell3 := Symbol 3
abbrev Strip := Cells 3
abbrev Label := Fin 17
def liveBit : Bool → Cell3
  | true => .input true
  | false => .work 0

def tag : Bool → Cell3
  | false => .work 1
  | true => .work 2

def seek (more : Bool) : Label := if more then 9 else 8
def turn (more : Bool) : Label := if more then 11 else 10
def rewind (more : Bool) : Label := if more then 2 else 12

def divide (odd more : Bool) (x : Cell3) : Instruction 17 3 :=
  match x with
  | .input true => if odd then ⟨6,x,.right⟩ else ⟨if more then 7 else 5,.work 0,.right⟩
  | .input false => ⟨seek more,x,.right⟩
  | _ => ⟨if more then (if odd then 7 else 6) else (if odd then 5 else 4),x,.right⟩

def takeBit (more : Bool) (x : Cell3) : Instruction 17 3 :=
  match x with
  | .input b => ⟨turn more,tag b,.left⟩
  | .work _ => ⟨seek more,x,.right⟩
  | .blank => ⟨16,x,.stay⟩

def goBack (more : Bool) (x : Cell3) : Instruction 17 3 :=
  match x with
  | .input false => ⟨rewind more,x,.left⟩
  | _ => ⟨turn more,x,.left⟩

def restore (x : Cell3) : Instruction 17 3 :=
  match x with
  | .work a => ⟨14,.input (a == 2),.right⟩
  | _ => ⟨15,x,.stay⟩

/-- 0–3 enter and rewind, 4–7 halve, 8–11 mark an input digit and
return, 12–13 restore the header. A shortage stops at the blank with marks retained. -/
def machine : Machine 17 3 where
  start := 0
  answer p := if p.val < 14 then none else some (p == 14)
  transition p x :=
    match p.val with
    | 0 => ⟨1,x,.left⟩
    | 1 => ⟨2,x,.left⟩
    | 2 => if x == .input false then ⟨3,x,.right⟩ else ⟨2,x,.left⟩
    | 3 => ⟨4,x,.right⟩
    | 4 => divide false false x
    | 5 => divide true false x
    | 6 => divide false true x
    | 7 => divide true true x
    | 8 => takeBit false x
    | 9 => takeBit true x
    | 10 => goBack false x
    | 11 => goBack true x
    | 12 => if x == .input false then ⟨13,x,.right⟩ else ⟨12,.input true,.left⟩
    | 13 => if x == .input false then ⟨14,x,.right⟩ else ⟨13,x,.right⟩
    | _ => restore x

def mass : Word → Nat
  | [] => 0
  | b :: w => b.toNat + mass w

def halve : Nat → Word → Word
  | _, [] => []
  | m, b :: w => (b && (m%2 == 1)) :: halve (m+b.toNat) w

theorem size (m : Nat) (w : Word) : (halve m w).length = w.length := by
  induction w generalizing m <;> simp [halve, *]

theorem quotient (m : Nat) (w : Word) :
    m/2 + mass (halve m w) = (m + mass w)/2 := by
  induction w generalizing m with
  | nil => simp [halve,mass]
  | cons b w ih =>
    have h := ih (m+b.toNat)
    have e : m%2 = 0 ∨ m%2 = 1 := by omega
    cases b <;> rcases e with e | e <;> simp [halve,mass,e] at h ⊢ <;> omega

def phase (m : Nat) : Label :=
  if m = 0 then 4 else if m = 1 then 5 else if m%2 = 0 then 6 else 7

theorem active (m : Nat) : machine.answer (phase m) = none := by
  unfold phase
  repeat' first | rfl | split

theorem digit (m : Nat) (b : Bool) :
    machine.transition (phase m) (liveBit b) =
      ⟨phase (m+b.toNat),liveBit (b && (m%2 == 1)),.right⟩ := by
  have e : m%2 = 0 ∨ m%2 = 1 := by omega
  cases b <;> rcases e with e | e <;> simp [phase,e] <;> repeat' first | rfl | omega | split

theorem finish (m : Nat) :
    machine.transition (phase m) (.input false) =
      ⟨seek (decide (2 ≤ m)),.input false,.right⟩ := by
  unfold phase
  by_cases h : 2 ≤ m
  · simp only [decide_eq_true h,if_neg (show m ≠ 0 by omega),if_neg (show m ≠ 1 by omega)]
    split <;> rfl
  · rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl <;> rfl

end ATL.Complexity.WidthControl
