import ATL.Complexity.SATCanvas

/-! The two auxiliary header bits belong to the sweep but have zero
capacity. The old delimiters are visible through the product tracks. -/
namespace ATL.Complexity.SATSpan
open Encoding SATStamp SATLayout SATReadRows SATCanvas

def data (z : Letter) := (BitTrack.read
  (SATPins.get (TrackProduct.read 16 SATPins.alphabet
    (TrackProduct.read 0 SATTracks.width (SATPhysical.exchange
      (inputView.get (exchange z)).2)).2).2).2).2

def Span (s : Base) (i : Int) (n : Nat) :=
  data (s (i+n)) = .blank ∧ ∀ j : Int, i ≤ j → j < i+n → data (s j) ≠ .blank

theorem size_eq (s : Base) (n i : Nat) :
    slots s i n = ((List.range n).flatMap (fun j => group s (i+j))).length := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [slots,show (i : Int)+1 = ↑(i+1 : Nat) by omega,ih,List.range_succ_eq_map,
      List.flatMap_cons,List.length_append,List.flatMap_map]
    simp [group,room,Nat.add_assoc,Nat.add_comm 1]
    rfl

variable (x : FormulaInput)
local notation "B" => List.length (encodeFormula x)

theorem contents (i : Int) : data (output x i) = SATPrefix.padded (encodeFormula x) i := by
  change (BitTrack.read (SATRepresentatives.original (SATRowInterface.classifiedTape
    (output x)) i)).2 = _
  rw [SATRowInterface.restore,SATRepresentatives.restore,SATMarks.contents]

theorem left : data (output x (-3)) = .blank := by rw [contents]; rfl

theorem span : Span (output x) (-2) (B+2) := by
  unfold Span
  rw [show (-2 : Int)+↑(B+2 : Nat) = B by omega,contents,SATPrefix.cells,
    if_neg (by omega),if_neg (by omega),Machine.initialTape_blank _ _ (.inr (by omega))]
  refine ⟨rfl,?_⟩
  intro j lo hi
  rw [contents,← SATMarks.contents]
  exact (SATMarks.pending x).dense j (by omega) hi

theorem empty (j : Int) (neg : j < 0) : room (output x j) = 0 := by
  have none (is : List Nat) (a : Rows) :
      SATMarkSweep.fill x a is j = a j := by
    induction is generalizing a with
    | nil => rfl
    | cons i is ih =>
      rw [SATMarkSweep.fill,ih]
      simp [row,SATStamp.set,stamp,show j ≠ (i : Int) by omega]
  simp only [room,output,physical,twice,SATMarkSweep.output,SATStamp.board,TrackProduct.joinTape,
    view,TrackProduct.plain,TrackProduct.unpack,SATPins.roundtrip,none]
  rfl

theorem capacity : slots (output x) (-2) (B+2) = (SATRetain.representatives x).length := by
  have h := size_eq (output x) B 0
  simp only [Nat.zero_add,Int.natCast_zero] at h
  rw [slots,slots,empty x _ (by decide),empty x _ (by decide),Nat.zero_add,Nat.zero_add,
    show (-2 : Int)+1+1 = 0 by decide,h,← SATReadRows.ordered]
  rfl

end ATL.Complexity.SATSpan
