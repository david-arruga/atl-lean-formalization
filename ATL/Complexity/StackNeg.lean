import ATL.Complexity.StackMap

/-! Negate exactly the top report, leaving the stack height and every
other truth vector unchanged. The counters are proof data only. -/
namespace ATL.Complexity.StackNeg
open Encoding RegionPass RegionTape DecisionLink DecisionSeq ProgramIndex StackTravel

abbrev machine := follow enter (follow (StackMap.machine Bool.not) home)

variable {q : Nat} (s : Tape 21) (r : Report q) (st : List (Report q))

theorem split :
    onTape s (r :: st) = place (store s (sep :: cells st))
      (origin (cells (r :: st))) (TapeView.raw 21 r.bits.toList) := by
  rw [onTape,cells,push]

theorem rewriteTop :
    let i := origin (cells (r :: st))
    Call (StackMap.machine Bool.not) i (onTape s (r :: st)) (q+1)
      true (i+q+1) (onTape s (RegionEval.neg r :: st)) := by
  let i := origin (cells (r :: st))
  let v := store s (sep :: cells st)
  have e : i+r.bits.toList.length = origin (sep :: cells st) := by
    simp [i,origin,cells,TapeView.raw]; omega
  have last : v (i+r.bits.toList.length) = sep := by
    rw [e]
    simp [v,store,place,RegionTape.write]
  have z := StackMap.call Bool.not r.bits.toList v i last
  have eq : origin (cells (RegionEval.neg r :: st)) = i := by
    simp [i,origin,length]
  rw [split,split s (RegionEval.neg r),eq]
  simpa only [Vector.length_toList,RegionEval.neg,Vector.toList_map] using z

theorem call (base : clear s) :
    Call machine (-3) (onTape s (r :: st)) (2*(cells (r :: st)).length+3)
      true (-3) (onTape s (RegionEval.neg r :: st)) := by
  let i := origin (cells (r :: st))
  have eq : origin (cells (RegionEval.neg r :: st)) = i := by simp [i,origin,length]
  have u : i+q+1 ≤ -3 := by
    simp [i,origin,cells,TapeView.raw]; omega
  have last := back s (RegionEval.neg r :: st) base (i+q+1) (by rw [eq]; omega) u
  have z := pass (top s (r :: st) base) (pass (rewriteTop s r st) last)
  rw [show 2*(cells (r :: st)).length+3 = (cells (r :: st)).length+2+
    (q+1+((-3-(i+q+1)).toNat+1)) by
      unfold i origin at *; omega]
  exact z

end ATL.Complexity.StackNeg
