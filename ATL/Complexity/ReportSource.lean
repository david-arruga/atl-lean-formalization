import ATL.Complexity.StagedPredecessor

/-! Address arithmetic for the leftmost stack report. A frame ends
with a separator even when there are no older reports. -/
namespace ATL.Complexity.ReportSource
open Encoding RegionPass RegionTape DecisionLink

theorem atIndex (v : Tape 21) (xs : Strip) (i : Int) (n : Nat) (lt : n < xs.length) :
    place v i xs (i+n) = xs[n] := by
  induction xs generalizing i n with
  | nil => simp at lt
  | cons x xs ih =>
    cases n with
    | zero => simp [place,write]
    | succ n =>
      rw [place,write,if_neg (by omega),show i+((n+1 : Nat) : Int) = i+1+n by omega,
        ih _ _ (by simp at lt; omega)]
      rfl

variable (x : GameInput) (r : Report x.states.val) (st : List (Report x.states.val))
local notation "Q" => x.states.val
local notation "S" => cells (r :: st)

def start := origin (S)
def dst (q : Nat) (n : Nat) := -(q : Int)+n

theorem size : (S).length = Q+1+(cells st).length := by
  simp [cells,TapeView.raw]; omega

theorem gap : start x r st + Q ≤ -4 := by
  unfold start origin
  rw [size]
  omega

theorem bit (n : Nat) (lt : n < Q) :
    layout x (r :: st) (start x r st+n) = .input (atS r ⟨n,lt⟩) := by
  rw [layout,store,start,atIndex _ _ _ _ (by rw [size]; omega)]
  simp only [cells]
  rw [List.getElem_append_left (by simp [TapeView.raw,lt])]
  simp [TapeView.raw,atS]

theorem separator : layout x (r :: st) (start x r st+Q) = sep := by
  rw [layout,store,start,atIndex _ _ _ _ (by rw [size]; omega)]
  simp only [cells,List.getElem_append_right (by simp [TapeView.raw] :
    (TapeView.raw 21 r.bits.toList).length ≤ Q)]
  simp [TapeView.raw]

theorem vacant : layout x (r :: st) (start x r st-1) = .blank :=
  StripCursor.before _ _ (StackTravel.indexed x)

theorem delimiter : layout x (r :: st) (-3) = .blank :=
  StackTravel.delimiter _ _ (StackTravel.indexed x)

theorem dense (j : Int) (l : -3 < j) (u : j < (encodeGame x).length) :
    layout x (r :: st) j ≠ .blank := by
  rw [layout,keep _ _ _ (by omega)]
  intro h
  have g := (RemainingMarks.initial x).dense j l u
  rw [h] at g
  exact g rfl

end ATL.Complexity.ReportSource
