import ATL.Complexity.FreshCode
import ATL.Complexity.TapeInsert

/-! Insert an absent membership bit at the cursor. Return on the
inserted bit so the ordinary mask reader consumes the enlarged field. -/
namespace ATL.Complexity.FreshInsert
open Encoding TapeView DecisionLink DecisionSeq TickPath

def clear : Machine 2 3 where
  start := 0
  answer q := if q == 0 then none else some true
  transition _ _ := ⟨1,.input false,.stay⟩

abbrev machine := AlphabetLift.extend 5 (follow (TapeInsert.insertTM 0) clear)

theorem run (u w : Word) :
    Call machine u.length (Machine.initialTape (u ++ w)) (2*w.length+2+1)
      true u.length (Machine.initialTape (u ++ false :: w)) := by
  let l := (raw 3 u).reverse
  have t := TapeInsert.path 0 l w
  have c : Path clear (view 0 l (.work 0 :: raw 3 w)) 1
      (view 1 l (.input false :: raw 3 w)) := stay _ _ rfl rfl
  have first : Call (TapeInsert.insertTM 0) l.length
      (tape (l.reverse ++ (raw 3 w ++ [.blank]))) (2*w.length+2) true l.length
      (tape (l.reverse ++ .work 0 :: raw 3 w)) := ⟨4,t,rfl⟩
  have last : Call clear l.length (tape (l.reverse ++ .work 0 :: raw 3 w)) 1 true
      l.length (tape (l.reverse ++ .input false :: raw 3 w)) := ⟨1,c,rfl⟩
  have h := AlphabetLift.call 5 (pass first last)
  rw [show l.length = u.length by simp [l,raw],show l.reverse = raw 3 u by simp [l],
    ← List.append_assoc,show raw 3 u ++ raw 3 w = raw 3 (u ++ w) by simp [raw],
    show raw 3 u ++ .input false :: raw 3 w = raw 3 (u ++ false :: w) by simp [raw],
    TapeSweep.pad,TapeView.input,AlphabetLift.initial,AlphabetLift.initial] at h
  exact h

end ATL.Complexity.FreshInsert
