import ATL.Complexity.ATSFlagTable

namespace ATL.Complexity.ATSRetained.Family.Tests
open Encoding ATSStack ATSFlagScan

private def x : ATSClauses.Instance 1 1 where
  positive := by decide
  clause _ j := (0,j == 1)

#guard (One.choices x none (some 0) false).count true == 1
#guard (One.choices x none (some 0) true).count true == 1
#guard (One.choices x none none (0 : Fin 1)).count true == 8
#guard (self (0 : Fin 1) (fun _ => false)).count true == 1
#guard (table x).length == 1
#guard (table x).head? == some (Access.sequence id [[false],[true],[false]])

private def data : List Word := [[],[true,false],[],[false,true,false]]
private def sample (count : Bool) (n : Nat) :=
  let p := Access.machine count
  let s := Access.sequence id data
  let y := p.runFrom (Access.pos .tag s n []) (s.length+1)
  if p.answer y.control == some true then some (y.stacks .out) else none

#guard sample true 0 == some (ATSPrintIndex.unary 4)
#guard sample false 0 == some []
#guard sample false 1 == some [false,true]
#guard sample false 2 == some []
#guard sample false 3 == some [false,true,false]

private def run (n : Nat) (w : Word) (fuel : Nat) :=
  let p := Loop.machine turn (!·) (some true)
  let s := Loop.point (!·) (fun _ => w) n [true]
  let y := p.runFrom s fuel
  if p.answer y.control == some true && y.stacks (.src true) == w &&
      y.stacks (.src false) == [] && y.stacks .count == [] &&
      [true,false].all (fun i => y.stacks (.tmp i) == [] && y.stacks (.work i) == [])
  then some (y.stacks .out) else none

#guard run 0 [false] 1 == some [true]
#guard run 1 [] 1 == none
#guard run 1 [] 10 == some [true]
#guard run 3 [false,true] 80 == some [true,false,true,false,true,true,false,true,true,true]
#guard run 4 [] 100 == some (List.replicate 7 true)

end ATL.Complexity.ATSRetained.Family.Tests
