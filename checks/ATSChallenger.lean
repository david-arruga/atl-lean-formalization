import ATL.Complexity.ATSChallengerSource

namespace ATL.Complexity.ATSFlagScan.Burst.Tests
open Encoding ATSStack ATSClauses

private def exampleGame (n : Nat) : Instance 1 (n+1) where
  positive := Nat.succ_pos _
  clause _ j := (0,j == 1)

private def u : Word := [true,false,true]
private def v : Word := [false,true]
private def r : Word := [true,true,false]

private def check (many : Bool) (n i ticks : Nat) (expected : Word) : Bool :=
  let p := machine (block true) many
  let y := p.runFrom (pos u v p.start n i 0 0 r) ticks
  y.control == .done && y.stacks .count == guarded n u &&
  y.stacks .index == guarded i v && y.stacks .saved == [] &&
  y.stacks .temp == [] && y.stacks .out == expected ++ r

private def one (n : Nat) (i : Fin (n+1)) (ticks : Nat) :=
  check false (n+1) i.val ticks (flags (One.choices (exampleGame n) none none i))

private def allActions (n : Nat) (ticks : Nat) :=
  check true (n+1) 0 ticks (menu (One.moves (exampleGame n) none none))

#guard !(one 0 0 22)
#guard one 0 0 23
#guard one 2 0 59
#guard one 2 1 59
#guard one 2 2 59
#guard !(one 2 2 58)
#guard allActions 0 (budget 1)
#guard allActions 2 (budget 3)
#guard !(allActions 2 (budget 3 - 1))
#guard check true 0 0 4 [false]
#guard (flags (One.choices (exampleGame 0) none none (0 : Fin 1))).length == 19
#guard (flags (One.choices (exampleGame 2) none none (1 : Fin 3))).length == 51

end ATL.Complexity.ATSFlagScan.Burst.Tests
