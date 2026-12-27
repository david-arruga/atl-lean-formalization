import ATL.Complexity.ATSPrintRoot

/-! Inspect a reversal, both final marks, and the degenerate period one. -/
namespace ATL.Complexity.ATSPrintRoot.Tests
open ATSStack

def probe (m p t : Nat) := program.runFrom (beginAt false (m*p) p 0) t

#guard (probe 3 2 1).stacks .result == []
#guard (probe 3 2 2).stacks .result == [true]
#guard (probe 3 2 3).stacks .spare == [true,true]
#guard (probe 3 2 3).stacks .period == []
#guard (probe 3 2 6).stacks .period == [true,true]
#guard (probe 3 2 9).stacks .size == []
#guard (probe 3 2 10).stacks .result == unary 4
#guard program.answer (probe 3 2 10).control == none
#guard program.answer (probe 3 2 11).control == some true
#guard (probe 3 2 11).stacks .result == unary 5
#guard (probe 0 3 2).stacks .result == unary 2
#guard (probe 11 1 24).stacks .result == unary 2
#guard (probe 11 3 46).stacks .result == unary 24
#guard (probe 19 2 80).stacks .result == unary 21

example (n p : Nat) (hp : 0 < p) :
    ∃ y, program.Path (beginAt false ((8*n+3)*p) p 0) (2*((8*n+3)*p)+4) y ∧
      program.answer y.control = some true ∧ y.stacks .result = unary ((8*n+3)*(p-1)+2) :=
  path (8*n+3) p hp (memory false ((8*n+3)*p) p 0 0) rfl rfl rfl rfl

example (m : Nat) :
    ∃ y, program.Path (beginAt false m 1 0) (2*m+4) y ∧
      program.answer y.control = some true ∧ y.stacks .result = [true,true] := by
  have h :=
    path m 1 (by decide) (memory false (m*1) 1 0 0) rfl rfl rfl rfl
  rw [Nat.mul_one,Nat.sub_self,Nat.mul_zero] at h
  exact h

end ATL.Complexity.ATSPrintRoot.Tests
