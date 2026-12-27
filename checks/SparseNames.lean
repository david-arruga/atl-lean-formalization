import ATL.Complexity.SparseLength

namespace ATL.Complexity.Sparse.Diagnostic
open Encoding Block.Paper SingleArena

#guard bits 0 == []
#guard bits 1 == [false]
#guard bits 2 == [true]
#guard bits 3 == [false,false]
#guard bits 8 == [true,false,false]
#guard (bits (2^100)).length == 100
#guard number (bits (2^100+11)) == 2^100+11
#guard (addr [[false],[true,true],[true],[true,true]] [true]).val == 1
#guard (addr [[false],[true,true],[true],[true,true]] []).val == 2
#guard (addr [[false],[true,true],[true],[true,true]] [false]).val == 4

def mixed : Expr (Fin 3) Nat :=
  .until (fun i => i ≠ 0) (.next (fun i => i = 0) (.atom (2^100)))
    (.always (fun i => i = 1) (.imp (.atom 0) (.atom (2^100))))

example : (inputWord mixed).length = 4+15+15+15+9+203+3+203 := by
  rw [length]
  decide

example : checkBack (inputWord mixed) = inputWord mixed :=
  identity (rename bits mixed) (by decide)

example : printed (by decide : 0 < 3) (image mixed) ↔ Satisfiable (by decide) mixed :=
  equivalent _ _

example (s : Bool) : ¬ SingleLiteral.language s (by decide : 0 < 1) (total []) := by
  intro h
  obtain ⟨f,e⟩ := readSource s (by decide : 0 < 1) h
  have a := congrArg List.length e
  rw [length,List.length_nil] at a
  omega

example (s : Bool) (k : Nat) (pos : 0 < k) :
    HardWriter.Reduces (language pos) (SingleLiteral.language s pos) := reduction s pos

end ATL.Complexity.Sparse.Diagnostic
