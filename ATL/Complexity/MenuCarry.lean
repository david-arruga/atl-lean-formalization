import ATL.Complexity.CountControl

/-! Advance a mixed-radix counter in place. A digit i has i spent
units at its right end. On a carry the restored units stay clear.
The left guard and the right stop occupy separate cells. -/
namespace ATL.Complexity.MenuCarry
open Encoding TickPath TapeView TapeSweep WidthControl WidthPass WidthReturn CountControl

abbrev guardCell : Cell3 := .work 1
abbrev stopCell : Cell3 := .work 2
abbrev C := Fin 7
def out (overflow : Bool) : C := if overflow then 4 else 3

def carry : Machine 7 3 where
  start := 0
  answer p := if p.val < 5 then none else some (p == 5)
  transition p x :=
    match p.val with
    | 0 => if x == one then ⟨2,x,.right⟩ else
        if x == guardCell then ⟨4,x,.right⟩ else ⟨1,x,.left⟩
    | 1 => ⟨if x == spent then 1 else 0,one,.left⟩
    | 2 => if x == zero then ⟨3,x,.right⟩ else ⟨2,spent,.right⟩
    | _ => if x == stopCell then ⟨if p == 3 then 5 else 6,x,.stay⟩ else ⟨p,x,.right⟩

/-- Nearest first, including the terminating zero. -/
def digit (i a : Nat) : Strip := zero :: (used i ++ units (a+1))

theorem clear (i : Nat) (l r : Strip) (ne : l ≠ []) :
    Path carry (prev 0 (digit i 0 ++ l) r) (i+2)
      (prev 0 l ((digit 0 i).reverse ++ r)) := by
  have a := TapeSweep.reverse (plain i) (fun _ => spent) (fun _ => one)
    (l := one :: l) (zero :: r) (M := carry) (p := 1) (by simp) rfl (by intro; rfl)
  have e : (plain i).map (fun _ => spent) = used i := by simp [plain,used]
  have f : (plain i).reverse.map (fun _ => one) = units i := by simp [plain,units,raw,one]
  rw [e,f,show (plain i).length = i by simp [plain]] at a
  have b := back (l := used i ++ one :: l) r (by simp) (M := carry)
    (p := 0) (q := 1) (x := zero) (y := zero) rfl rfl
  have c := back (l := l) (units i ++ zero :: r) ne (M := carry)
    (p := 1) (q := 0) (x := one) (y := one) rfl rfl
  have h := join (join b a) c
  rw [Nat.add_comm 1 i] at h
  rw [digit,digit,List.reverse_cons,show used 0 = [] from rfl,List.nil_append,units_rev,
    units_succ,units_succ,show units 0 = [] from rfl,List.cons_append,List.append_assoc,
    List.cons_append,List.nil_append,List.append_assoc,List.singleton_append]
  exact h

theorem advance (i a : Nat) (l r : Strip) :
    Path carry (prev 0 (digit i (a+1) ++ l) r) (2*i+5)
      (view 3 (digit (i+1) a ++ l) r) := by
  have h := clear i (units (a+1) ++ l) r (by rw [units_succ]; simp)
  have e : digit i 0 ++ (units (a+1) ++ l) = digit i (a+1) ++ l := by
    simp only [digit,List.cons_append,List.append_assoc,units_succ,show units 0 = [] from rfl,
      List.nil_append]
  rw [e,digit.eq_def 0 i,List.reverse_cons,show used 0 = [] from rfl,List.nil_append,units_rev,
    List.append_assoc,List.singleton_append] at h
  have b : Path carry (prev 0 (units (a+1) ++ l) (units (i+1) ++ zero :: r)) 1
      (view 2 (units (a+1) ++ l) (units (i+1) ++ zero :: r)) := by
    rw [units_succ,List.cons_append]
    exact right _ _ rfl rfl
  have c := forward (plain (i+1)) (fun _ => one) (fun _ => spent) (units (a+1) ++ l)
    (zero :: r) (M := carry) (p := 2) rfl (by intro; rfl)
  rw [show (plain (i+1)).map (fun _ => one) = units (i+1) by simp [units,plain,raw,one],
    show (plain (i+1)).reverse.map (fun _ => spent) = used (i+1) by simp [used,plain],
    show (plain (i+1)).length = i+1 by simp [plain]] at c
  rw [digit.eq_def (i+1) a,List.cons_append,List.append_assoc,show 2*i+5 = i+2+1+(i+1)+1 by omega]
  exact join (join (join h b) c) (right _ _ rfl rfl)

theorem cross (i : Nat) (l r : Strip) (b : Bool) :
    Path carry (view (out b) l ((digit 0 i).reverse ++ r)) (i+2)
      (view (out b) (digit 0 i ++ l) r) := by
  have h := forward (plain (i+1)) (fun _ => one) (fun _ => one) l (zero :: r)
    (M := carry) (p := out b) (by cases b <;> rfl) (by intro; cases b <;> rfl)
  rw [show (plain (i+1)).map (fun _ => one) = units (i+1) by simp [units,plain,raw,one],
    show (plain (i+1)).reverse.map (fun _ => one) = units (i+1) by simp [units,plain,raw,one],
    show (plain (i+1)).length = i+1 by simp [plain]] at h
  rw [digit,show used 0 = [] from rfl,List.nil_append,List.reverse_cons,units_rev,
    List.append_assoc,List.singleton_append,List.cons_append]
  exact join (u := 1) h (right _ _ (by cases b <;> rfl) (by cases b <;> rfl))

end ATL.Complexity.MenuCarry
