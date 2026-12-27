import ATL.Complexity.ATSPrintRows

/-! Inspect a reversal including a false payload, count a zero-width
frame, and check that the extracted row has the greatest index. -/
namespace ATL.Complexity.ATSPrintRows.Tests
open Encoding ATSStack ATSPrintIndex

def read (s : Word) (t : Nat) := program.runFrom ⟨program.start,initial s⟩ t
def raw := false :: Frame.stream id [[true],[true,false]]

#guard raw == [false,true,true,false,true,true,false,true,false]
#guard (read raw 1).stacks .src == raw.tail
#guard (read raw 10).stacks .work == raw.tail.reverse
#guard (read raw 11).stacks .count == [true]
#guard (read raw 15).stacks .temp == [true,false]
#guard (read raw 16).stacks .count == [true,true]
#guard (read raw 19).stacks .temp == [true,false]
#guard program.answer (read raw 21).control == none
#guard program.answer (read raw 22).control == some true
#guard (read raw 22).stacks .row == [false,true]
#guard (read [false,false] 6).stacks .count == [true]
#guard (read [false,false] 6).stacks .row == []

def miniature (i : Fin 3) : Listed.Row 0 2 3 :=
  ⟨#v[i.val == 2,false],Fin.elim0,fun j => Fin.elim0 j⟩

#guard (read (tableInput miniature) 100).stacks .count == unary 3
#guard (read (tableInput miniature) 100).stacks .row == (rowInput (miniature 2)).reverse

example {k p N : Nat} (f : Fin (N+1) → Listed.Row k p (N+1)) :
    ∃ y, program.Path ⟨program.start,initial (tableInput f)⟩
      (10*((tableInput f).length+1)) y ∧
      program.answer y.control = some true ∧ y.stacks .count = unary (N+1) ∧
      y.stacks .row = (rowInput (f (Fin.last N))).reverse := by
  let vs := (((List.finRange N).map Fin.castSucc).map f).reverse.map rowInput
  have e : rows f = rowInput (f (Fin.last N)) :: vs := by
    rw [rows,List.finRange_succ_last,List.map_append,List.reverse_append]
    rfl
  have h := decode _ _ _ ((expansion f).trans (congrArg frames e))
  have l : vs.length = N := by simp [vs]
  rw [l] at h
  exact ⟨_,h,rfl,rfl,rfl⟩

example (x : Fin 3) : (rowInput (miniature x)).length ≤ (tableInput miniature).length :=
  row_le miniature x

end ATL.Complexity.ATSPrintRows.Tests
