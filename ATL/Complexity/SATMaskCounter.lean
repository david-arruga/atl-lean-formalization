import ATL.Complexity.SATChoices
import ATL.Complexity.TapeSweep

/-! A big-endian counter between two blank guards. The head leaves
the left guard, reaches the right guard and returns with the carry.
False reports overflow and restores the zero mask. -/
namespace ATL.Complexity.SATMaskCounter
open Encoding TapeView TapeSweep TickPath DecisionLink

def bump : Word → Bool × Word
  | [] => (true,[])
  | b :: w =>
    let t := bump w
    (b && t.1,(b ^^ t.1) :: t.2)

def state (b : Bool) : Fin 6 := if b then 2 else 3
def halt (b : Bool) : Fin 6 := if b then 4 else 5

def machine : Machine 6 0 where
  start := 0
  answer q := if q.val < 4 then none else some (q == 5)
  transition q z := match q.val,z with
    | 0,_ => ⟨1,z,.right⟩
    | 1,.input _ => ⟨1,z,.right⟩
    | 1,_ => ⟨2,z,.left⟩
    | _,.input b => ⟨state (b && q == 2),.input (b ^^ (q == 2)),.left⟩
    | _,_ => ⟨halt (q == 2),z,.stay⟩

abbrev Strip := Cells 0

def frame (l r : Strip) (w : Word) :=
  tape (l.reverse ++ .blank :: (raw 0 w ++ .blank :: r))

theorem sweep (w : Word) (l r : Strip) (ne : l ≠ []) :
    Path machine (view 1 l (raw 0 w ++ .blank :: r)) (2*w.length+1)
      (prev (state (bump w).1) l (raw 0 (bump w).2 ++ .blank :: r)) := by
  induction w generalizing l with
  | nil => exact back r ne rfl rfl
  | cons b w ih =>
    have a := TapeView.right l (raw 0 w ++ .blank :: r) (M := machine)
      (p := 1) (q := 1) (x := .input b) (y := .input b) rfl rfl
    have d := back (l := l) (raw 0 (bump w).2 ++ .blank :: r) ne (M := machine)
      (p := state (bump w).1) (q := state (b && (bump w).1))
      (x := .input b) (y := .input (b ^^ (bump w).1))
      (by cases (bump w).1 <;> rfl) (by cases (bump w).1 <;> rfl)
    rw [List.length_cons,show 2*(w.length+1)+1 = 1+(2*w.length+1)+1 by omega]
    exact join (join a (ih (.input b :: l) (by simp))) d

theorem call (l r : Strip) (w : Word) :
    Call machine l.length (frame l r w) (2*w.length+3)
      (!(bump w).1) l.length (frame l r (bump w).2) := by
  have a := TapeView.right l (raw 0 w ++ .blank :: r) (M := machine)
    (p := 0) (q := 1) (x := .blank) (y := .blank) rfl rfl
  have d := TapeView.stay l (raw 0 (bump w).2 ++ .blank :: r) (M := machine)
    (p := state (bump w).1) (q := halt (bump w).1) (x := .blank) (y := .blank)
    (by cases (bump w).1 <;> rfl) (by cases (bump w).1 <;> rfl)
  rw [show 2*w.length+3 = 1+(2*w.length+1)+1 by omega]
  exact ⟨halt (bump w).1,join (join a (sweep w (.blank :: l) r (by simp))) d,
    by cases (bump w).1 <;> rfl⟩

end ATL.Complexity.SATMaskCounter
