import ATL.Complexity.FrozenFinish

/-! Drop the second frame after saving its bits elsewhere. Keep the
first report at the address formerly occupied by the second one. -/
namespace ATL.Complexity.GuardProjection
open Encoding RegionPass RegionTape DecisionLink DecisionSeq StackTravel

def select (b _ : Bool) := b
abbrev combine := PairSweep.machine select
abbrev machine := follow enter (follow combine home)

variable {q : Nat} (s : Tape 21) (r t : Report q) (st : List (Report q))

theorem vector :
    List.zipWith select r.bits.toList t.bits.toList = r.bits.toList := by
  rw [← Vector.toList_zipWith]
  congr 1
  apply Vector.ext
  intro i h
  simp [select]

theorem merge (base : clear s) :
    Call combine (origin (cells (r :: t :: st))) (onTape s (r :: t :: st))
      (q*(2*q+3)+(q+2)) true (origin (cells st)) (onTape s (r :: st)) := by
  have h := PairFinish.loop select s base r.bits.toList t.bits.toList [] (cells st) (by simp)
  simp only [List.length_nil,Nat.add_zero,Vector.length_toList,List.nil_append,
    PairRound.strip,PairSweep.marks,List.map_nil,vector] at h
  exact ⟨7,h,rfl⟩

theorem call (base : clear s) :
    Call machine (-3) (onTape s (r :: t :: st))
      ((cells (r :: t :: st)).length + q*(2*q+3) + q + (cells st).length + 5)
      true (-3) (onTape s (r :: st)) := by
  have z := back s (r :: st) base (origin (cells st))
    (by simp [origin,cells,TapeView.raw]; omega) (by unfold origin; omega)
  rw [show (-3-origin (cells st)).toNat = (cells st).length by unfold origin; omega] at z
  have h := pass (top s (r :: t :: st) base) (pass (merge s r t st base) z)
  rw [show (cells (r :: t :: st)).length + q*(2*q+3) + q + (cells st).length + 5 =
    (cells (r :: t :: st)).length+2+(q*(2*q+3)+(q+2)+((cells st).length+1)) by omega]
  exact h

abbrev handler := RegionLift.lift (RowTrack.lift (StackTrip.trip true machine))

theorem indexed (x : GameInput) (i : Nat) (c : Vector Bool x.players.val)
    (g u : Report x.states.val) (ys : List (Report x.states.val))
    (h : CounterCriterion.Site x i (.until c))
    (room : (g :: u :: ys).length ≤ x.formula.decode.nodeCount) :
    ∃ d ≤ StackDisj.cost (encodeGame x).length,
      Call handler i (RegionSweep.layout x (g :: u :: ys)) d true i
        (RegionSweep.layout x (g :: ys)) := by
  obtain ⟨mem,w,e⟩ := h
  have l := (RemainingMarks.initial x).below i (List.mem_reverse.mpr mem)
  have bit := MarkedNeg.bit x i mem true (false :: true :: c.toList ++ w) e
  have p := call (ReturnMark.park x i) g u ys (ReturnMark.clearPark x i)
  have z := StackTrip.roundTrip x i (cells (g :: u :: ys)) (ys := cells (g :: ys)) true l bit p
  have a := footprint x (g :: u :: ys) room
  have b := footprint x ys (by simp only [List.length_cons] at room; omega)
  have cap := (GameBounds.decoded (x := x) (w := encodeGame x) (by simp)).states
  have := Nat.mul_le_mul cap (show 2*x.states.val+3 ≤ 2*(encodeGame x).length+3 by omega)
  exact ⟨_,by unfold StackDisj.cost; omega,RegionLift.call (RowTrack.call (RowOffsets.marks x) z)⟩

end ATL.Complexity.GuardProjection
