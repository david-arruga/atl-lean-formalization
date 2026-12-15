import ATL.Complexity.WheelControl

/-! Advancing the stream once leaves the head at the same menu
delimiter. Wraparound and ordinary reads take the same number of ticks. -/
namespace ATL.Complexity.WheelRead
open Encoding TickPath TapeView TapeSweep MenuCarry WheelControl DecisionLink

def after (u : Word) (b : Bool) (v : Word) (r : WidthControl.Strip) :=
  if v.isEmpty then row [] (u ++ [b]) r else row (u ++ [b]) v r

theorem read (l r : WidthControl.Strip) (ne : l ≠ []) (u v : Word) (b : Bool) :
    Path machine (prev 0 l (stopCell :: row u (b :: v) r)) (2*u.length+6)
      (prev (done b) l (stopCell :: after u b v r)) := by
  have p := seek l r ne u v b
  have a := back (l := ink b :: (u.reverse.map ink ++ stopCell :: l))
    (M := machine) (p := inspect b) (q := rewind b v.isEmpty)
    (x := (raw 3 v ++ .blank :: r).headD .blank)
    (y := (raw 3 v ++ .blank :: r).headD .blank)
    (raw 3 v ++ .blank :: r).tail (by simp)
    (by cases b <;> rfl) (by cases b <;> cases v <;> rfl)
  have e : (raw 3 v ++ .blank :: r).headD .blank :: (raw 3 v ++ .blank :: r).tail =
      raw 3 v ++ .blank :: r := by cases v <;> rfl
  rw [e] at a
  have g := cross l (raw 3 v ++ .blank :: r) ne (u ++ [b]) b v.isEmpty
  rw [List.reverse_append,List.reverse_singleton,List.singleton_append,List.map_cons,
    List.cons_append,List.length_append,List.length_singleton] at g
  have t := join (join p a) g
  rw [show 2+u.length+1+1+(u.length+1+1) = 2*u.length+6 by omega] at t
  cases v <;> simpa [after,row,raw,List.append_assoc] using t

variable {k : Nat} {d : Menus k} {ds : MenuSweep.Digits}

theorem call (l r : WidthControl.Strip) (a : MenuLayout.Ready d ds)
    (u v : Word) (b : Bool) :
    Call machine (MenuCall.pos l d) (MenuCall.frame l ds (row u (b :: v) r))
      (2*u.length+6) b (MenuCall.pos l d) (MenuCall.frame l ds (after u b v r)) := by
  have p := read (MenuSweep.marks ds ++ guardCell :: l) r (by simp) u v b
  have h (p : Q) (w : WidthControl.Strip) :
      prev p (MenuSweep.marks ds ++ guardCell :: l) (stopCell :: w) =
        ⟨p,MenuCall.pos l d,MenuCall.frame l ds w⟩ := by
    have e := MenuCall.start l w a
    cases t : MenuSweep.marks ds ++ guardCell :: l with
    | nil => simp at t
    | cons x xs =>
      rw [t] at e
      have j := congrArg Config.head e
      have f := congrArg Config.tape e
      change (xs.length : Int) = MenuCall.pos l d at j
      change tape (xs.reverse ++ x :: stopCell :: w) = MenuCall.frame l ds w at f
      simp only [prev,view,j,f]
  rw [h,h] at p
  exact ⟨_,p,by cases b <;> rfl⟩

end ATL.Complexity.WheelRead
