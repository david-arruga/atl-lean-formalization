import ATL.Complexity.ATSReplayEngine

namespace ATL.Complexity.ATSOracleTape.Engine.Tests
open Encoding

/- Write a marked blank to the left of the word and return to it after
crossing the origin twice. The query bits must leave in the order 1,0.
A false reply provokes an immediate second query on the cleared buffer. -/
private def T : Table 9 1 where
  start := 0
  answer q := if q.val < 7 then none else some (q.val == 7)
  instruction q s := match q.val with
    | 0 => .ordinary ⟨1,.input true,.left⟩ (some true)
    | 1 => .ordinary ⟨2,.work 0,.right⟩ none
    | 2 => .ordinary ⟨3,s,.right⟩ none
    | 3 => .ordinary ⟨4,s,.left⟩ (some false)
    | 4 => .ordinary ⟨if s == .input true then 5 else 8,s,.left⟩ none
    | 5 => if s == .work 0 then .ask 6 7 else .ask 8 8
    | _ => .ask 7 8

private def result (w : Word) (t : Nat) (bs : Word) :=
  let x := (program T).runFrom (loaded w t bs [false,true]) (2*t+2)
  match x.control with
  | .test => some (Result.test ((x.stacks .query).map bit))
  | .done b => some (.done b)
  | _ => none

#guard result [] 0 [] == some (.done false)
#guard result [] 5 [] == some (.done false)
#guard result [] 6 [] == some (.test [true,false])
#guard result [false,true,false] 6 [] == some (.test [true,false])
#guard result [] 6 [true] == some (.done true)
#guard result [] 6 [false] == some (.done false)
#guard result [true,false] 7 [false] == some (.test [])
#guard result [] 7 [false,false] == some (.done true)
#guard result [] 7 [false,true] == some (.done false)
#guard result [] 8 [true,false,true] == some (.done true)
#guard result [] 9 [false,false,true] == some (.done true)

example (w : Word) (t : Nat) (bs : Word) :
    Frame.drive T t (Frame.initial T w) bs = Frame.follow T bs (seek T t (start T w)) :=
  Frame.drive_eq _ _ _ _ _ (Frame.initial_models ..)

end ATL.Complexity.ATSOracleTape.Engine.Tests
