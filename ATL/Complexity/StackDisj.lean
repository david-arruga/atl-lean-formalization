import ATL.Complexity.PairFinish
import ATL.Complexity.OperatorSwitch

/-! Concrete disjunction on two top reports. Exactly one region is
removed, and the lower stack is independent of the two bit vectors. -/
namespace ATL.Complexity.StackDisj
open Encoding RegionPass RegionEval RegionTape DecisionLink DecisionSeq StackTravel

abbrev combine := PairSweep.machine Bool.or
abbrev machine := follow enter (follow combine home)

variable {q : Nat} (s : Tape 21) (r t : Report q) (st : List (Report q))

theorem vector :
    (disj r t).bits.toList = List.zipWith Bool.or r.bits.toList t.bits.toList := by
  rw [← Vector.toList_zipWith]
  congr 1
  apply Vector.ext
  intro i h
  simp [disj,atS]

theorem merge (base : clear s) :
    Call combine (origin (cells (r :: t :: st))) (onTape s (r :: t :: st))
      (q*(2*q+3)+(q+2)) true (origin (cells st)) (onTape s (disj r t :: st)) := by
  have h := PairFinish.loop Bool.or s base r.bits.toList t.bits.toList [] (cells st)
    (by simp)
  simp only [List.length_nil,Nat.add_zero,Vector.length_toList,List.nil_append,
    PairRound.strip,PairSweep.marks,List.map_nil,← vector] at h
  exact ⟨7,h,rfl⟩

theorem call (base : clear s) :
    Call machine (-3) (onTape s (r :: t :: st))
      ((cells (r :: t :: st)).length + q*(2*q+3) + q + (cells st).length + 5)
      true (-3) (onTape s (disj r t :: st)) := by
  have z := back s (disj r t :: st) base (origin (cells st))
    (by simp [origin,cells,TapeView.raw]; omega) (by unfold origin; omega)
  rw [show (-3-origin (cells st)).toNat = (cells st).length by unfold origin; omega] at z
  have h := pass (top s (r :: t :: st) base) (pass (merge s r t st base) z)
  rw [show (cells (r :: t :: st)).length + q*(2*q+3) + q + (cells st).length + 5 =
    (cells (r :: t :: st)).length+2+(q*(2*q+3)+(q+2)+((cells st).length+1)) by omega]
  exact h

abbrev handler := StackTrip.trip false machine
def cost (n : Nat) := 2*(n*(n+1))+n*(2*n+3)+3*n+13

theorem handles (x : GameInput) :
    StackDriver.Handles handler x .disj (cost (encodeGame x).length) := by
  intro j mem w e st out room step
  cases st with
  | nil => contradiction
  | cons r st =>
    cases st with
    | nil => contradiction
    | cons t st =>
      cases step
      have l := (RemainingMarks.initial x).below j (List.mem_reverse.mpr mem)
      have bit := MarkedNeg.bit x j mem false (true :: false :: w) e
      have h := call (ReturnMark.park x j) r t st (ReturnMark.clearPark x j)
      have z := StackTrip.roundTrip x j (cells (r :: t :: st)) (ys := cells (disj r t :: st))
        false l bit h
      have a := footprint x (r :: t :: st) (Nat.le_of_lt room)
      have b := footprint x st (by simp only [List.length_cons] at room; omega)
      have cap := (GameBounds.decoded (x := x) (w := encodeGame x) (by simp)).states
      have := Nat.mul_le_mul cap (show 2*x.states.val+3 ≤ 2*(encodeGame x).length+3 by omega)
      exact ⟨_,by unfold cost; omega,z⟩

end ATL.Complexity.StackDisj
