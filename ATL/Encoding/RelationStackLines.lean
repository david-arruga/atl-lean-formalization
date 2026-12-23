import ATL.Encoding.RelationStackLoop

/-! Restore the column cursor before each row advance. A fresh test
after the last row leaves the full reversed log for the final reset. -/
namespace ATL.Encoding.Listed.Relation.StackSweep
open ATL.Complexity VM Forward RelationCheck
open Gather (push push_append)

variable {R : Type} {q r p : Nat}

def tablePos (X : Table q p) : Position := ⟨Rows.menus X,[],0⟩
def endPos (X : Table q p) : Position := ⟨[],(Rows.menus X).reverse,q⟩
def resetSteps (X : Table q p) := 2*(Rows.menus X).reverse.length+1+(2*q+1)+3

variable (next : R) (back : Bool) (X : Table q p) (Y : Table r p)

theorem reset_run (right : Bool) (y : Position) (w : Nat) (o : Word) :
    let D := cursorStage right Cursor.rewind next
    Transfer D D.start (oriented right (endPos X) y w o)
      (resetSteps X) next (oriented right (tablePos X) y w o) := by
  have g := rewind_run right next y w o [] (Rows.menus X).reverse q
  rw [show push (Rows.menus X).reverse [] = Rows.menus X by simp [push]] at g
  exact g

def line (back : Bool) (next : R) :=
  let L := cursorStage false Cursor.move next
  let T := splice (cursorStage true Cursor.rewind L.start) L
  splice (colLoop back T.start) T

def lineSteps (i : Fin q) := colSweeps back X Y i (List.finRange r) +
  (resetSteps Y+(2*(Rows.record (X.menu i)).length+3))

theorem line_run (i : Fin q) (l a o : Word) :
    let D := line back next
    Transfer D D.start (layout (rowPos X i l a) (tablePos Y) r o)
      (lineSteps back X Y i) next
      (layout ⟨l,push (Rows.record (X.menu i)) a,i.val+1⟩ (tablePos Y) r
        (push (Sweep.written back X Y i (List.finRange r)) o)) := by
  let v := push (Sweep.written back X Y i (List.finRange r)) o
  let L := cursorStage false Cursor.move next
  let T := splice (cursorStage true Cursor.rewind L.start) L
  have h := advance_run false next (tablePos Y) r v (X.menu i) l a i.val
  have g := reset_run L.start Y true (rowPos X i l a) r v
  have f := col_run T.start back X Y i (List.finRange r) l a [] o 0 (Sweep.order r)
  rw [List.length_finRange,Nat.zero_add,show push (Sweep.fields Y (List.finRange r)) [] =
      (Rows.menus Y).reverse by simp [push]; rfl] at f
  exact splice_run _ _ f (splice_run _ _ g h)

def rowLoop (back : Bool) (target : R) := looping (line back ()) (hasRow false) target

def rowSweeps (is : List (Fin q)) := (is.map fun i => lineSteps back X Y i+1).sum+1

theorem row_run (is : List (Fin q)) (a o : Word) (n : Nat) (ok : Sweep.numbered n is) :
    Transfer (rowLoop back next) (.inl ())
      (layout ⟨Sweep.fields X is,a,n⟩ (tablePos Y) r o)
      (rowSweeps back X Y is) next
      (layout ⟨[],push (Sweep.fields X is) a,n+is.length⟩ (tablePos Y) r
        (push (Sweep.payload back X Y is) o)) := by
  induction is generalizing a n o with
  | nil => exact loop_exit _ _ _ rfl
  | cons i is ih =>
    obtain ⟨rfl,e⟩ := Sweep.head n i is ok
    have tail := ih (push (Rows.record (X.menu i)) a)
      (push (Sweep.written back X Y i (List.finRange r)) o) (i.val+1) e
    have body := line_run () back X Y i (Sweep.fields X is) a o
    have live := has_row false (X.menu i) (Sweep.fields X is) a i.val (tablePos Y) r o
    rw [Sweep.payload,List.flatMap_cons,push_append,Sweep.fields,List.flatMap_cons,
      push_append,List.length_cons,show i.val+(is.length+1) = i.val+1+is.length by omega]
    rw [show rowSweeps back X Y (i::is) = lineSteps back X Y i+rowSweeps back X Y is+1 by
      rw [rowSweeps,List.map_cons,List.sum_cons,rowSweeps]; omega]
    exact loop_step _ _ _ live body tail

theorem reset_time : 2*resetSteps X = Sweep.resetCost X+4 := by
  unfold resetSteps Sweep.resetCost Cursor.resetTime
  omega

theorem row_time (is : List (Fin q)) :
    2*rowSweeps back X Y is = Sweep.rowTime back X Y is + (6*r+8)*is.length+1 := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    have t := col_time back X Y i (List.finRange r)
    rw [List.length_finRange] at t
    have e := reset_time Y
    unfold rowSweeps Sweep.rowTime at *
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,List.length_cons,
      lineSteps,Sweep.rowCost,Cursor.moveTime,Nat.mul_succ (6*r+8)]
    omega

end ATL.Encoding.Listed.Relation.StackSweep
