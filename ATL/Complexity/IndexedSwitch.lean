import ATL.Complexity.IndexedBit

/-! Uniform dispatch for the six valid tags. Each selected body
runs at the original start, with the original stack and all tracks. -/
namespace ATL.Complexity.IndexedSwitch
open Encoding Instructions DecisionLink DecisionSeq IndexedBit StackDriver

structure Body where
  n : Nat
  tm : Machine n 45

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
    (choose (choose (leaf d.always) (leaf d.reach)) (stop 45 false))

theorem dispatch (o : Op k p) (w : Word) {s v : Tape 45} {i : Int} {t : Nat} {b : Bool}
    (h : InputCursor.At (MarkedNeg.project (fun j => (RowTrack.read (s j)).2)) i (put o w))
    (body : Call (select d o).tm i s t b i v) :
    Call (machine d) i s (t+6) b i v := by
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

open IndexedAtom RegionPass

variable (x : GameInput)
local notation "Stack" => List (Report x.states.val)
local notation "OpX" => Op x.players.val x.atoms.val

def Step {n : Nat} (M : Machine n 45) (o : OpX) (accept : Bool) (b : Nat) : Prop :=
  ∀ (i : Nat), i ∈ ProgramIndex.startsAt x → ∀ r, (encodeGame x).drop i = put o r →
    ∀ st out : Stack, st.length < x.formula.decode.nodeCount → RegionStack.step x o st = some out →
      ∃ t ≤ b, Call M i (layoutAt x st) t accept i (layoutAt x (if accept then out else st))

theorem handler (o : OpX) (ok : Bool) (b : Nat)
    (a : Step x (select d o).tm o ok b) :
    Step x (machine d) o ok (b+6) := by
  intro i mem r e st out room h
  obtain ⟨t,le,c⟩ := a i mem r e st out room h
  have lt := (RemainingMarks.initial x).below i (List.mem_reverse.mpr mem)
  have f := MarkedNeg.cursor x st i (Nat.le_of_lt lt)
  rw [e] at f
  refine ⟨_,Nat.add_le_add_right le _,dispatch d o r ?_ c⟩
  simpa only [layoutAt,RowTrack.tape,RowTrack.unpack] using f

end ATL.Complexity.IndexedSwitch
