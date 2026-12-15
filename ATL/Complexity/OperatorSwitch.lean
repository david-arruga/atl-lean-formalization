import ATL.Complexity.MarkedBit

/-! Uniform dispatch for the six valid tags. Each selected body
runs at the original start, with the original stack and both tracks. -/
namespace ATL.Complexity.OperatorSwitch
open Encoding Instructions DecisionLink DecisionSeq MarkedBit StackDriver

structure Body where
  n : Nat
  tm : Machine n 21

structure Table where
  atom : Body
  neg : Body
  disj : Body
  next : Body
  always : Body
  reach : Body

variable (d : Table) {k p : Nat}

def select : Op k p → Body
  | .atom _ => d.atom
  | .neg => d.neg
  | .disj => d.disj
  | .next _ => d.next
  | .always _ => d.always
  | .until _ => d.reach

abbrev leaf (b : Body) := follow rewind b.tm
abbrev machine :=
  choose (choose (choose (leaf d.atom) (leaf d.neg)) (choose (leaf d.disj) (leaf d.next)))
    (choose (choose (leaf d.always) (leaf d.reach)) (stop 21 false))

theorem dispatch (o : Op k p) (w : Word) {s v : Tape 21} {i : Int} {t : Nat}
    (h : InputCursor.At (MarkedNeg.project s) i (put o w))
    (body : Call (select d o).tm i s t true i v) :
    Call (machine d) i s (t+6) true i v := by
  rw [show t+6 = 1+(1+(1+(3+t))) by omega]
  cases o with
  | atom a =>
    refine zero _ (InputCursor.head h) ?_
    refine zero _ (InputCursor.head (InputCursor.tail h)) ?_
    refine zero _ (InputCursor.head (InputCursor.tail (InputCursor.tail h))) ?_
    exact pass (back _ _) body
  | neg =>
    refine zero _ (InputCursor.head h) ?_
    refine zero _ (InputCursor.head (InputCursor.tail h)) ?_
    refine one _ (InputCursor.head (InputCursor.tail (InputCursor.tail h))) ?_
    exact pass (back _ _) body
  | disj =>
    refine zero _ (InputCursor.head h) ?_
    refine one _ (InputCursor.head (InputCursor.tail h)) ?_
    refine zero _ (InputCursor.head (InputCursor.tail (InputCursor.tail h))) ?_
    exact pass (back _ _) body
  | next c =>
    refine zero _ (InputCursor.head h) ?_
    refine one _ (InputCursor.head (InputCursor.tail h)) ?_
    refine one _ (InputCursor.head (InputCursor.tail (InputCursor.tail h))) ?_
    exact pass (back _ _) body
  | always c =>
    refine one _ (InputCursor.head h) ?_
    refine zero _ (InputCursor.head (InputCursor.tail h)) ?_
    refine zero _ (InputCursor.head (InputCursor.tail (InputCursor.tail h))) ?_
    exact pass (back _ _) body
  | «until» c =>
    refine one _ (InputCursor.head h) ?_
    refine zero _ (InputCursor.head (InputCursor.tail h)) ?_
    refine one _ (InputCursor.head (InputCursor.tail (InputCursor.tail h))) ?_
    exact pass (back _ _) body

theorem handler (x : GameInput) (o : Op x.players.val x.atoms.val) (b : Nat)
    (a : Handles (select d o).tm x o b) :
    Handles (machine d) x o (b+6) := by
  intro i mem r e st out room h
  obtain ⟨t,le,c⟩ := a i mem r e st out room h
  have lt := (RemainingMarks.initial x).below i (List.mem_reverse.mpr mem)
  have f := MarkedNeg.cursor x st i (Nat.le_of_lt lt)
  rw [e] at f
  exact ⟨_,Nat.add_le_add_right le _,dispatch d o r f c⟩

theorem negation (x : GameInput) (a b c g u : Body) :
    Handles (machine ⟨a,⟨_,MarkedNeg.machine⟩,b,c,g,u⟩) x .neg
      (MarkedNeg.cost (encodeGame x).length+6) :=
  handler _ x .neg _ (MarkedNeg.handles x)

end ATL.Complexity.OperatorSwitch
