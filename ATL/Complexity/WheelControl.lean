import ATL.Complexity.FoldExecution

/-! A circular stream of truth bits to the right of a stop cell.
Consumed bits retain their values. The last read restores the entire stream. -/
namespace ATL.Complexity.WheelControl
open Encoding TickPath TapeView TapeSweep WidthControl MenuCarry

abbrev Q := Fin 11
def ink (b : Bool) : Cell3 := if b then .work 1 else .work 0
def inspect (b : Bool) : Q := if b then 3 else 4
def rewind (b restore : Bool) : Q :=
  if restore then (if b then 5 else 6) else (if b then 7 else 8)
def done (b : Bool) : Q := if b then 9 else 10

def machine : Machine 11 3 where
  start := 0
  answer p := if p.val < 9 then none else some (p == 9)
  transition p x :=
    match p.val with
    | 0 => ⟨1,x,.right⟩
    | 1 => ⟨2,x,.right⟩
    | 2 => match x with
      | .input b => ⟨inspect b,ink b,.right⟩
      | _ => ⟨2,x,.right⟩
    | 3 | 4 => ⟨rewind (p == 3) (x == .blank),x,.left⟩
    | _ =>
      let b := p == 5 || p == 7
      if x == stopCell then ⟨done b,x,.left⟩
      else ⟨p,if p.val < 7 then .input (x == ink true) else x,.left⟩

def row (u v : Word) (r : Strip) := u.map ink ++ (raw 3 v ++ .blank :: r)

theorem seek (l r : Strip) (ne : l ≠ []) (u v : Word) (b : Bool) :
    Path machine (prev 0 l (stopCell :: row u (b :: v) r)) (2+u.length+1)
      (view (inspect b) (ink b :: (u.reverse.map ink ++ stopCell :: l))
        (raw 3 v ++ .blank :: r)) := by
  have start : Path machine (prev 0 l (stopCell :: row u (b :: v) r)) 1
      (view 1 l (stopCell :: row u (b :: v) r)) := by
    cases l with
    | nil => contradiction
    | cons => exact TapeView.right _ _ rfl rfl
  have go := TapeView.right l (row u (b :: v) r) (M := machine)
    (x := stopCell) (p := 1) (q := 2) (y := stopCell) rfl rfl
  have f := forward u ink ink (stopCell :: l) (.input b :: (raw 3 v ++ .blank :: r))
    (M := machine) (p := 2) rfl (by intro a; cases a <;> rfl)
  have read := TapeView.right (u.reverse.map ink ++ stopCell :: l)
    (raw 3 v ++ .blank :: r) (M := machine) (x := .input b) (p := 2)
    (q := inspect b) (y := ink b) rfl rfl
  exact join (join (join start go) f) read

theorem cross (l r : Strip) (ne : l ≠ []) (u : Word) (b erase : Bool) :
    Path machine (prev (rewind b erase) (u.reverse.map ink ++ stopCell :: l) r) (u.length+1)
      (prev (done b) l (stopCell :: (u.map (fun x => if erase then .input x else ink x) ++ r))) := by
  have p := TapeSweep.reverse u.reverse ink (fun x => if erase then .input x else ink x)
    (l := stopCell :: l) r (by simp) (M := machine) (p := rewind b erase)
    (by cases b <;> cases erase <;> rfl) (by intro x; cases b <;> cases erase <;> cases x <;> rfl)
  rw [List.reverse_reverse,List.length_reverse] at p
  exact join p (back _ ne (by cases b <;> cases erase <;> rfl)
    (by cases b <;> cases erase <;> rfl))

end ATL.Complexity.WheelControl
