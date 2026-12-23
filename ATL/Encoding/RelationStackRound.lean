import ATL.Encoding.RelationStackLines

/-! A complete stage of the relation iteration. The last four sweeps
each push one barrier bit. The two tables are ready for another pass. -/
namespace ATL.Encoding.Listed.Relation.StackSweep
open ATL.Complexity VM Forward RelationCheck
open Gather (push push_append)

variable {R : Type} {q r p : Nat}

def appendOne : Plan SweepLane
  | .inl i => (some (.inl i),if i.val = 14 then .push true else .keep)
  | .inr j => (some (.inr j),.keep)

def twiceOne (next : R) := splice (hop () appendOne) (hop next appendOne)
def closeRound (next : R) := splice (twiceOne (Sum.inl () : Unit ⊕ Unit)) (twiceOne next)

variable (next : R) (back : Bool) (X : Table q p) (Y : Table r p)

theorem one_bit (x y : Position) (w : Nat) (o : Word) :
    Transfer (hop next appendOne) () (layout x y w o) 1 next (layout x y w (true::o)) := by
  have h : apply appendOne (layout x y w o) = layout x y w (true::o) := sweep_ext rfl rfl
  rw [← h]
  exact .exit rfl rfl

theorem two_bits (x y : Position) (w : Nat) (o : Word) :
    Transfer (twiceOne next) (.inl ()) (layout x y w o) 2 next (layout x y w (true::true::o)) :=
  splice_run _ _ (one_bit () x y w o) (one_bit next x y w (true::o))

theorem close_run (x y : Position) (w : Nat) (o : Word) :
    Transfer (closeRound next) (closeRound next).start (layout x y w o)
      4 next (layout x y w (push barrier o)) :=
  splice_run _ _ (two_bits (.inl () : Unit ⊕ Unit) x y w o) (two_bits next x y w (true::true::o))

def roundStage (back : Bool) (target : R) :=
  let D := closeRound target
  let T := splice (cursorStage false Cursor.rewind D.start) D
  splice (rowLoop back T.start) T

def roundSteps := rowSweeps back X Y (List.finRange q)+(resetSteps X+4)

def roundData (o : Word) := layout (tablePos X) (tablePos Y) r o

theorem round_run (o : Word) :
    let D := roundStage back next
    Transfer D D.start (roundData X Y o) (roundSteps back X Y) next
      (roundData X Y (push (cycleBits X Y back) o)) := by
  let v := push (Sweep.payload back X Y (List.finRange q)) o
  let D := closeRound next
  let T := splice (cursorStage false Cursor.rewind D.start) D
  have f := row_run T.start back X Y (List.finRange q) [] o 0 (Sweep.order q)
  rw [List.length_finRange,Nat.zero_add,show push (Sweep.fields X (List.finRange q)) [] =
      (Rows.menus X).reverse by simp [push]; rfl] at f
  have g := reset_run D.start X false (tablePos Y) r v
  have h := close_run next (tablePos X) (tablePos Y) r v
  rw [Sweep.code,push_append]
  exact splice_run _ _ f (splice_run _ _ g h)

theorem round_time :
    2*roundSteps back X Y = Sweep.time back X Y+(6*r+8)*q+2 := by
  have h := row_time back X Y (List.finRange q)
  rw [List.length_finRange] at h
  have e := reset_time X
  unfold roundSteps Sweep.time
  omega

theorem round_bound (N : Nat) (hq : q ≤ N) (hr : r ≤ N)
    (hx : ∀ i, VM.Fits (X.menu i) N) (hy : ∀ j, VM.Fits (Y.menu j) N) :
    2*roundSteps back X Y ≤ Sweep.budget N+(6*N+8)*N+2 := by
  rw [round_time]
  exact Nat.add_le_add_right (Nat.add_le_add (Sweep.bound back hq hr hx hy)
    (Nat.mul_le_mul (by omega) hq)) 2

end ATL.Encoding.Listed.Relation.StackSweep
