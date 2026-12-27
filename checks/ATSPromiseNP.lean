import ATL.Complexity.ATSPromiseNP

namespace ATL.Complexity.ATSPromise.Tests
open Encoding Listed ATSStack ATSPrintIndex

private def scan (s : Skip.Q) (w : Word) (r p k a : Nat) :=
  let m := Skip.scanner s
  let y := m.runFrom (Skip.pos s w r p k a 0 (indexWidth 3) 0 0) (8*w.length+4)
  if m.answer y.control == some true then some (y.stacks .src,y.stacks .width,
    y.stacks .menus,y.stacks .labels) else none

private def tailBits : Word := [true,false,true,false,false]
private def xs : List (List (Fin 3)) := [[],[2,2,1],[0]]
private def menu : Wire.Menu 3 := ⟨xs,by decide⟩
private def exampleRow : Listed.Row 2 3 3 :=
  ⟨#v[true,false,true],fun i => if i.val == 0 then xs else [[1],[]],by
    intro i; split <;> decide⟩

#guard scan .actions tailBits 0 0 0 0 == some (tailBits,unary (indexWidth 3),[],[])
#guard scan .actions (Skip.proposals xs ++ tailBits) 0 0 0 3 ==
  some (tailBits,unary (indexWidth 3),[],[])
#guard scan .actions (Skip.proposals xs ++ tailBits) 0 0 0 1 ==
  some (Skip.proposals xs.tail ++ tailBits,unary (indexWidth 3),[],[])
#guard scan .menus (Skip.choices [menu,menu] ++ tailBits) 0 0 2 0 ==
  some (tailBits,unary (indexWidth 3),unary 2,[])
#guard scan .rows (Skip.lines (by decide) [exampleRow,exampleRow] ++ tailBits) 2 3 2 0 ==
  some (tailBits,unary (indexWidth 3),unary 2,unary 3)
#guard scan .rows (Skip.lines (by decide) [exampleRow,exampleRow] ++ tailBits) 1 3 2 0 ==
  some (Skip.lines (by decide) [exampleRow] ++ tailBits,unary (indexWidth 3),unary 2,unary 3)

private def agrees (n : Nat) (w : Word) :=
  w == Certificate.bits (Certificate.pack (Guess.positions n w))

#guard agrees 0 []
#guard agrees 3 [false,true,true,false,false]
#guard !agrees 2 [false,true,true]
#guard !agrees 2 [false,true,false,true]
#guard !agrees 2 [false]
#guard !agrees 2 []
#guard Guess.value [false,true,true,false,false] 1 == 2
#guard Guess.value [true,true] 2 == 0
#guard (Listed.Certificate.check exampleRow (fun _ => true) (fun _ => false) [false,false]).out
#guard !(Listed.Certificate.check exampleRow (fun _ => true) (fun _ => true)
  [true,true,true,false,false]).out
#guard !(Listed.Certificate.check exampleRow (fun _ => true) (fun _ => true) [false,false,true]).out
#guard !(Listed.Certificate.check exampleRow (fun _ => false) (fun _ => false) [false,false]).out

example : ∃ K : Language, InNP K ∧ (∀ w, ATSOnWords.Promised w → (K w ↔ ATSOnWords.Pre w)) ∧
    ∀ L, InNP L → HardWriter.Reduces L K := predecessorComplete

end ATL.Complexity.ATSPromise.Tests
