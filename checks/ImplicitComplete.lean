import ATL.Complexity.ImplicitComplete

namespace ATL.Complexity.Implicit.Evaluate.Tests
open Encoding Guarded

private def f : Guard 2 := .disj (.neg (.atom 0 0)) (.conj (.atom 1 1) (.neg (.atom 0 8)))
private def a (i : Fin 2) := i.val
private def b (_ : Fin 2) := 0
private def word := Wire.put f [false,true,true,true]
private def execute (v : Fin 2 → Nat) :=
  let u := trace v 1 word (fun _ => 2*word.length+1) word.length
  (table.runFrom (atState .read u.reverse []) (u.length+1)).stacks true

#guard execute a == [true]
#guard execute b == [false]
#guard execute (fun _ => 1) == [true]
#guard trace b 1 word (fun _ => 2*word.length+1) word.length == code b f

private def row : Guarded.Row 2 1 2 :=
  ⟨#v[true],fun _ => ⟨2,by decide⟩,⟨[(.atom 0 8,0),(f,1),(.top,0)],1⟩⟩
private def run (c : Vector Bool 2) (x y : Word) :=
  Access.resultBit row c #v[false,true] x y

#guard run #v[true,false] [] [false,true,false]
#guard !(run #v[true,true] [] [false,true,false])
#guard !(run #v[true,false] [true,true,false] [])
#guard run #v[false,true] [] [true,false]
#guard Access.resultBit {row with program := ⟨[],1⟩} #v[false,true] #v[false,true] [] []

example : ATSRetained.Family.Bit Upper.bank Upper.answer := Upper.answerBit
example : InSigma2P Wire.Pre := Upper.complete.1
example (L : Language) (h : InSigma2P L) : HardWriter.Reduces L Wire.Pre :=
  Upper.complete.2 L h

end ATL.Complexity.Implicit.Evaluate.Tests
