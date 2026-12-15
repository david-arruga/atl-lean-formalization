import ATL.Complexity.TapeDelete
import ATL.Complexity.DecisionSeq

/-! The length change is physical. The head has the same absolute
address before and after each call, on an arbitrary left context. -/
namespace ATL.Complexity.TapeSplice
open Encoding TapeView WidthControl WidthReturn DecisionLink DecisionSeq TapeInsert TapeDelete

def plainTape (l : Strip) (w : Word) := tape (l.reverse ++ raw 3 w)
def marked (l : Strip) (m : Fin 3) (w : Word) := tape (l.reverse ++ .work m :: raw 3 w)

theorem pad (s : Strip) : tape (s ++ [.blank]) = tape s := by
  funext i
  simp only [tape]
  rw [List.getElem?_append]
  split
  · rfl
  split
  · rfl
  · rename_i h
    rw [List.getElem?_eq_none (Nat.le_of_not_gt h)]
    cases i.toNat - s.length <;> rfl

theorem insert (l : Strip) (m : Fin 3) (w : Word) :
    Call (insertTM m) l.length (plainTape l w) (2*w.length+2) true l.length (marked l m w) := by
  have p := TapeInsert.path m l w
  simp only [view,suffixCells,← List.append_assoc,pad] at p
  exact ⟨4,p,rfl⟩

theorem delete (l : Strip) (m : Fin 3) (w : Word) :
    Call deleteTM l.length (marked l m w) (2*w.length+3) true l.length (plainTape l w) := by
  have p := TapeDelete.path m l w
  simp only [view,suffixCells,← List.cons_append,← List.append_assoc,pad] at p
  exact ⟨5,p,rfl⟩

theorem original (u w : Word) :
    plainTape (raw 3 u).reverse w = Machine.initialTape (u ++ w) := by
  rw [plainTape,List.reverse_reverse,← input,raw,raw,raw,List.map_append]

theorem roundtrip (u w : Word) (m : Fin 3) :
    let s := Machine.initialTape (a := 3) (u ++ w)
    Call (follow (insertTM m) deleteTM) u.length s (4*w.length+5) true u.length s := by
  have h := pass (insert (raw 3 u).reverse m w) (delete _ _ _)
  rw [original,List.length_reverse,raw,List.length_map,
    show 2*w.length+2+(2*w.length+3) = 4*w.length+5 by omega] at h
  exact h

end ATL.Complexity.TapeSplice
