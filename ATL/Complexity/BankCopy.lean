import ATL.Complexity.BankView

/-! Copy a positive unary header without consuming it. The entry
selector indicates how many of the first two fields to skip. -/
namespace ATL.Complexity.BankCopy
open Encoding Block TickPath TapeView TapeSweep BankView

abbrev P := Fin 8
def tag : Cell → Cell
  | .input b => if b then .work 2 else .work 1
  | _ => .work 3

def recover : Cell → Cell
  | .work a => if a == 3 then .blank else .input (a == 2)
  | x => x

def machine (entry : P) : Machine 8 9 where
  start := 0
  answer p := if p == 7 then some true else none
  transition p x :=
    match p.val with
    | 0 => ⟨1,tag x,.left⟩
    | 1 => if x == .blank then ⟨entry,x,.right⟩ else ⟨1,x,.left⟩
    | 2 => ⟨if x == .input false then 3 else 2,x,.right⟩
    | 3 => ⟨if x == .input false then 4 else 3,x,.right⟩
    | 4 => if x == .input true then ⟨5,.work 0,.left⟩ else ⟨6,x,.right⟩
    | 5 => if x == .blank then ⟨6,unitCell,.right⟩ else ⟨5,x,.left⟩
    | _ =>
      match x with
      | .input _ => ⟨6,x,.right⟩
      | .work a => if a == 8 then ⟨6,x,.right⟩ else
          if a == 0 then ⟨4,.input true,.right⟩ else ⟨7,recover x,.stay⟩
      | _ => ⟨7,x,.stay⟩

variable (e : P)

theorem retreat (n j : Nat) (u : Word) (r : Strip) :
    Path (machine e) (prev 5 (leftPart (n+1) j u) r) (u.length+j)
      (view 5 (blanks n) (.blank :: (units j ++ (raw 9 u ++ r)))) := by
  have a := TapeSweep.reverse u.reverse Symbol.input Symbol.input (l := units j ++ blanks (n+1))
    r (by simp [blanks_succ]) (M := machine e) (p := 5) rfl (by intro b; cases b <;> rfl)
  have b := TapeSweep.reverse (List.replicate j true) (fun _ => unitCell) (fun _ => unitCell)
    (l := blanks (n+1)) (raw 9 u ++ r) (by simp [blanks_succ]) (M := machine e) (p := 5)
    rfl (by intro; rfl)
  simp only [List.reverse_reverse,List.length_reverse,List.map_reverse] at a
  simp at b
  have c := join a b
  simpa only [leftPart,blanks_succ,prev,units,raw] using c

theorem returnPath (n j : Nat) (u : Word) (r : Strip) :
    Path (machine e) (view 6 (unitCell :: blanks n) (units j ++ (raw 9 u ++ r)))
      (j+u.length) (view 6 (leftPart n (j+1) u) r) := by
  have a := forward (List.replicate j true) (fun _ => unitCell) (fun _ => unitCell)
    (unitCell :: blanks n) (raw 9 u ++ r) (M := machine e) (p := 6) rfl (by intro; rfl)
  have b := forward u Symbol.input Symbol.input (units j ++ unitCell :: blanks n)
    r (M := machine e) (p := 6) rfl (by intro; rfl)
  simp at a
  rw [List.map_reverse] at b
  have eq : units (j+1) ++ blanks n = units j ++ unitCell :: blanks n := by
    simp [units,List.replicate_succ']
  rw [leftPart,eq]
  exact join a b

theorem round (n j : Nat) (u : Word) (r : Strip) :
    Path (machine e) (view 4 (leftPart (n+1) j u) (.input true :: r))
      (2*(u.length+j)+3) (view 4 (leftPart n (j+1) (u ++ [true])) r) := by
  have a := back (l := leftPart (n+1) j u) r (by simp [leftPart,blanks_succ])
    (M := machine e) (p := 4) (q := 5) (x := .input true) (y := .work 0) rfl rfl
  have b := retreat e n j u (.work 0 :: r)
  have c := right (blanks n) (units j ++ (raw 9 u ++ .work 0 :: r)) (M := machine e)
    (p := 5) (q := 6) (x := .blank) (y := unitCell) rfl rfl
  have d := returnPath e n j u (.work 0 :: r)
  rw [show 2*(u.length+j)+3 = 1+(u.length+j)+1+(j+u.length)+1 by omega,
    show leftPart n (j+1) (u ++ [true]) = .input true :: leftPart n (j+1) u by simp [leftPart,raw]]
  exact join (join (join (join a b) c) d) (right _ _ rfl rfl)

end ATL.Complexity.BankCopy
