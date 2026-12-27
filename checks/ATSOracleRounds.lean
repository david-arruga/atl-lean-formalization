import ATL.Complexity.ATSOracleRoundsPhysical

/-! Probe the binary packet itself, degree-zero setup, repeated
submissions, and a negative answer that is nevertheless present. -/
namespace ATL.Complexity.ATSOracleRounds.Tests
open Encoding ATSStack

def reply (v : Word) : Bool := v == [false,true,false,false,false]

#guard packet [] [] 1 == [false,false,false]
#guard packet [] [] 2 == [false,false,false,false,false]
#guard packet [] [false] 1 == [false,true,false,false,false]
#guard packet [true] [true] 1 == [true,false,true,true,false,true,false]
#guard packet [true] [false,true] 2 ==
  [true,false,true,true,true,false,false,false,true,false,false]
#guard cost 0 2 == 15
#guard cost 3 1 == 25
#guard (Oracle.runFrom controller reply (beginAt [] [] 2) 12).buffer == packet [] [] 2
#guard (Oracle.runFrom controller reply (beginAt [] [] 2) 15).stacks .old == [false]
#guard (Oracle.runFrom controller reply (beginAt [] [] 2) 27).buffer == packet [] [false] 1
#guard (Oracle.runFrom controller reply (beginAt [] [] 2) 30).stacks .old == [true,false]
#guard Oracle.observe (program 0) (fun _ => true) [] 15 == some true
#guard Oracle.observe (program 0) (fun _ => false) [true] 19 == some false
#guard Oracle.observe (program 1) reply [] (bound 1 0) == some true
#guard Oracle.observe (program 1) (fun _ => false) [] (bound 1 0) == some false
#guard Oracle.observe (program 2) (fun _ => true) [false] (bound 2 1) == some true

example (O : Word → Bool) : Path O (beginAt [] [false] 1) 12
    ⟨.ask,memory [] [false] 1,[false,true,false,false,false]⟩ :=
  query_path O [] [false] 1

example : Oracle.DecidesWithin (program 0) (fun _ => true)
    (ATSSequential.projection (fun _ => True) 0 0) (fun n => (n+2)^(degree 0)) := by
  apply stack (V := fun _ => True) (k := 0) _ (fun _ => Iff.rfl)
  intro x a r
  exact ⟨fun _ => ⟨[false],rfl,trivial⟩,fun _ => rfl⟩

example {O : Word → Bool} {V : Language} {s k : Nat} (e : Exact O V s k) :
    ATSOracleTape.DecidesWithin (Oracle.compile (program s)) O
      (ATSSequential.projection V s k) (exponent s) :=
  controller_decides e (fun _ => Iff.rfl)

end ATL.Complexity.ATSOracleRounds.Tests
