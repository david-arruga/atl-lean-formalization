import ATL.Complexity.WidthPass

/-! Rewind for another round or restore both the count and the field. -/
namespace ATL.Complexity.WidthReturn
open Encoding TapeView TapeSweep TickPath WidthControl WidthPass

def plain (n : Nat) : Word := List.replicate n true
def suffixCells (w : Word) : Strip := raw 3 w ++ [.blank]

theorem bank_eq (l : Strip) (d : Word) :
    bank l d = (true :: d).reverse.map liveBit ++ zero :: l := by
  simp [bank,liveBit,one]

theorem again (l : Strip) (d : Word) (r : Strip) :
    Path machine (prev 2 (bank l d) (zero :: r)) (d.length+2) (before l d r) := by
  have rev := TapeSweep.reverse (true :: d).reverse liveBit liveBit
    (l := zero :: l) (zero :: r) (M := machine) (p := 2) (by simp) rfl
    (by intro b; cases b <;> rfl)
  rw [List.reverse_reverse,List.length_reverse,List.length_cons,← bank_eq] at rev
  exact join (u := 1) rev (right _ _ rfl rfl)

theorem clean (l : Strip) (d : Word) (r : Strip) :
    Path machine (prev 12 (bank l d) (zero :: r)) (d.length+2)
      (view 13 (zero :: l) ((plain (d.length+1)).map liveBit ++ zero :: r)) := by
  have rev := TapeSweep.reverse (true :: d).reverse liveBit (fun _ => one)
    (l := zero :: l) (zero :: r) (M := machine) (p := 12) (by simp) rfl
    (by intro b; cases b <;> rfl)
  rw [List.reverse_reverse,List.length_reverse,List.length_cons,← bank_eq,List.map_const',
    List.length_cons] at rev
  have e : (plain (d.length+1)).map liveBit = List.replicate (d.length+1) one := by
    simp [plain,liveBit,one]
  rw [e]
  exact join (u := 1) rev (right _ _ rfl rfl)

theorem cross (l : Strip) (n : Nat) (r : Strip) :
    Path machine (view 13 (zero :: l) ((plain (n+1)).map liveBit ++ zero :: r)) (n+2)
      (view 14 (zero :: bank l (plain n)) r) := by
  have a := forward (plain (n+1)) liveBit liveBit (zero :: l) (zero :: r)
    (M := machine) (p := 13) rfl (by intro b; cases b <;> rfl)
  rw [show (plain (n+1)).length = n+1 by simp [plain],
    show plain (n+1) = true :: plain n from List.replicate_succ,← bank_eq] at a
  rw [show plain (n+1) = true :: plain n from List.replicate_succ]
  exact join (u := 1) a (right _ _ rfl rfl)

def done (l : Strip) (n : Nat) (u w : Word) :=
  view (14 : Label) (zero :: bank l (plain n)) (u.map tag ++ suffixCells w)

def cleanup : Machine 17 3 where
  start := 14
  transition := machine.transition
  answer p := if p.val < 15 then none else some (p == 15)

theorem untag (l : Strip) (u w : Word) :
    Path cleanup (view 14 l (u.map tag ++ suffixCells w)) (u.length+1)
      (view 15 (raw 3 u.reverse ++ l) (suffixCells w)) := by
  have a := forward u tag Symbol.input l (suffixCells w)
    (M := cleanup) (p := 14) rfl (by intro b; cases b <;> rfl)
  apply join a
  cases w with
  | nil => exact stay _ _ rfl rfl
  | cons b w => exact stay _ _ rfl rfl

theorem restore_count (l : Strip) (d u w : Word) :
    Path machine (prev 12 (bank l d) (zero :: (u.map tag ++ suffixCells w)))
      (2*d.length+4) (done l d.length u w) := by
  rw [show 2*d.length+4 = d.length+2+(d.length+2) by omega]
  exact join (clean ..) (cross ..)

end ATL.Complexity.WidthReturn
