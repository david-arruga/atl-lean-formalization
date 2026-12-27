import ATL.Complexity.ATSPromiseFrame

namespace ATL.Complexity.ATSPromise.Tests
open Encoding ATSStack

private def field (w : Word) (t : Nat) :=
  let p := Header.table
  let y := p.runFrom (Header.pos false w 0) t
  if p.answer y.control == some true then some (y.stacks true,y.stacks false) else none

#guard field [false,true] 1 == some ([],[true])
#guard field (putHeader 3 [false,true]) 3 == none
#guard field (putHeader 3 [false,true]) 4 == some ([true,true,true],[false,true])

private def cmp (x y : Word) :=
  let p := Compare.table
  let z := p.runFrom (Compare.pos false x y []) (x.length+1)
  z.stacks none

#guard cmp [] [true] == [true]
#guard cmp [true,false] [true,false,true] == [true]
#guard cmp [true,false] [true,true,false] == [false]
#guard cmp [true,false] [true] == [false]
#guard (List.finRange 1).flatMap (Address.candidate 0) == []
#guard (List.finRange 5).flatMap (Address.candidate 4) == [true,true,true,true]
#guard (List.finRange 5).flatMap (Address.candidate 2) == [true,true]

private def loop : Program Unit Unit Bool where
  start := ()
  answer _ := none
  input _ := none
  instruction _ _ := ((),fun _ => .stay)

#guard sample loop (fun _ => none) 1 [] == none
#guard (ATSOracleTape.Setup.feed loop.limit id id (clockWire (fun _ => none)) 0 0 1).observe [] 256
  == some false
#guard (finish.tick ⟨none,fun _ => [false]⟩).control == some false
#guard (finish.tick ⟨none,fun _ => [true]⟩).control == some true

example : ∃ V : Language, InP V ∧ ∀ x : Query,
    V (ATSVerifier.Family.pair x.word x.guess) ↔ x.guess.head?.getD false = true := by
  apply extension Query.word Query.guess (b:=fun x => x.guess.head?.getD false)
  have e := ATSRetained.Family.lookup certificate (ATSRetained.Family.constant inputs 0)
    (fun o => o.getD false)
  simpa only [List.head?_eq_getElem?,inputs] using e

end ATL.Complexity.ATSPromise.Tests
