import ATL.Complexity.ATSPrintVisitPath

/-! Inspect a rejected candidate, an accepted ordinal past zero,
scratch cleanup and reentry with a nonempty output stack. -/
namespace ATL.Complexity.ATSPrintVisit.Tests
open Encoding ATSStack ATSPrintIndex

def read (xs : Word) (t : Nat) :=
  program.runFrom ⟨program.start,stacks (input xs ++ [true,false]) [false,true]⟩ t

#guard input [] == [false]
#guard input [false,true] == [true,false,true,true,false]
#guard output [] == [false,true,true,true]
#guard output [true] == Flat.lastAddress ++ Flat.lastAction
#guard output [false,true] == unary 16 ++ Flat.lastAddress ++ Flat.lastAction
#guard output [true,false,true] ==
  Flat.lastAddress ++ unary 32 ++ Flat.lastAddress ++ Flat.lastAction
#guard (read [false,true] 18).stacks .ordinal == unary 16
#guard (read [false,true] 18).stacks .out == [false,true]
#guard (read [false,true] 36).stacks .temp == unary 16
#guard (read [false,true] 36).stacks .ordinal == []
#guard (read [false,true] 36).stacks .out == unary 16 ++ [false,true]
#guard (read [false,true] 53).stacks .temp == []
#guard (read [false,true] 53).stacks .ordinal == unary 16
#guard (read [false,true] 77).stacks .ordinal == unary 32
#guard program.answer (read [false,true] 113).control == none
#guard program.answer (read [false,true] 114).control == some true
#guard (read [false,true] 114).stacks .src == [true,false]
#guard (read [false,true] 114).stacks .out ==
  Flat.lastAction.reverse ++ Flat.lastAddress.reverse ++ unary 16 ++ [false,true]
#guard (read [false,true] 114).stacks .ordinal == []
#guard (read [false,true] 114).stacks .temp == []
#guard (read [] 5).stacks .out == [true,true,true,false,false,true]

example (xs ys r : Word) :
    program.Path ⟨.tag,stacks (input xs ++ input ys) r⟩ (64*(xs.length+1)^2)
      ⟨.done,stacks (input ys) ((output xs).reverse ++ r)⟩ :=
  path xs (input ys) r

example (s r : Word) (i : Nat) :
    program.Path (pos .tag (true::false::s) r (16*i) 0) (32*i+27)
      (pos .tag s r (16*(i+1)) 0) :=
  candidate false s r i

end ATL.Complexity.ATSPrintVisit.Tests
