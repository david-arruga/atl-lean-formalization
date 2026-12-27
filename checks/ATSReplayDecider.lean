import ATL.Complexity.ATSReplayDecider

namespace ATL.Complexity.ATSOracleTape.Pipeline.Tests
open Encoding ATSClauses.Binary

/- Query the positive unit clause. After a negative reply query the
empty conjunction. Accept a positive first answer without further queries. -/
private def positive : Word := printForm [three ([],true) ([],true) ([],true)]

private def T : Table 13 0 where
  start := 0
  answer q := if q.val < 11 then none else some (q.val == 11)
  instruction q s :=
    if h : q.val < 8 then
      .ordinary ⟨⟨q.val+1,by omega⟩,s,.stay⟩ positive[q.val]?
    else if q.val == 8 then .ask 9 11
    else if q.val == 9 then .ordinary ⟨10,s,.left⟩ (some false)
    else .ask 12 11

private def packet (i : Fin 32) (a : Bool) (z : Word) :=
  ATSSequential.input [] (fun _ => a) i z

private def test (u : Word) (d : Nat := 4) (ticks : Nat := 800) :=
  (program T d).observe u ticks

#guard positive.length == 8
#guard test [] == some false
#guard test [true,true] == some false
#guard test (packet 0 false []) == some false
#guard test (packet 0 true [false,true]) == some false
#guard test (packet 0 false [true]) == some true
#guard test (packet 1 true []) == some true
#guard test (packet 1 false []) == some true
#guard test (packet 2 false [true]) == some false
#guard test (packet 31 true [false]) == some true
#guard test (packet 31 true [false]) 4 0 == none
#guard test ((packet 1 true []).take 64) == some false
#guard test (false :: List.replicate 64 true) == some false
#guard test (false :: false :: List.replicate 63 true ++ [true]) == some true
#guard test (false :: List.replicate 64 false) 20 800 == none
#guard test (false :: List.replicate 64 false) 20 1121 == none
#guard test (false :: List.replicate 64 false) 20 1122 == some false
#guard test (false :: List.replicate 4 false) 0 == some false

example : InP (language T 4) := inP T 4

example (d : Nat) (u : Word) :
    ∃ t ≤ 7565*(u.length+1)^4, ∃ b, (program T d).compile.FirstHalt u t b ∧
      (b = true ↔ verify T d u = true) := quartic T d u

end ATL.Complexity.ATSOracleTape.Pipeline.Tests
