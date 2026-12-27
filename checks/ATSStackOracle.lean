import ATL.Complexity.ATSStackOracleHalt

/-! Submit a two-bit query and immediately ask a second, empty query.
The branch on the first reply changes the polarity of the second.
The stack edit at the start is checked across both submissions. -/
namespace ATL.Complexity.ATSStack.Oracle.Tests

def P : Table (Fin 7) Unit Bool where
  start := 0
  answer q := if q = 5 then some false else if q = 6 then some true else none
  input _ := some id
  instruction q c :=
    if q = 0 then .ordinary 1 (fun _ => .push false) (some true)
    else if q = 1 then .ordinary 2 (fun _ => .stay) (c ())
    else if q = 2 then .ask 3 4
    else if q = 3 then .ask 5 6
    else .ask 6 5

def test (v : List Bool) := v == [true,false]

#guard (run P test [] 1).buffer == [true]
#guard (run P test [] 2).buffer == [true,false]
#guard submitted P (run P test [] 2) == some [true,false]
#guard (run P test [] 3).control == 4
#guard (run P test [] 3).buffer == []
#guard submitted P (run P test [] 3) == some []
#guard (run P test [] 4).stacks () == [false]
#guard observe P test [] 4 == some true
#guard observe P (fun _ => false) [] 4 == some false
#guard observe P (fun _ => true) [true] 4 == some false
#guard observe P test [false,true] 8 == some true
#guard submitted P (run P test [true] 8) == none
#guard slot 0 2 == 14
#guard slot 0 3 == 24
#guard slot 0 4 == 36

example : request P (ATSOracleTape.run (compile P) test [] 14) = some [true,false] :=
  (exact_query P test [] 14 _).mpr ⟨2,rfl,rfl⟩

example : request P (ATSOracleTape.run (compile P) test [] 24) = some [] :=
  (exact_query P test [] 24 _).mpr ⟨3,rfl,rfl⟩

example : request P (ATSOracleTape.run (compile P) test [] 23) = none :=
  (snapshot P test [] 2).silent 23 (by decide) (by decide)

example : PhysicalFirst P test [] 36 true := by
  apply first_halt P test [] (i := 4)
  refine ⟨rfl,?_⟩
  intro i hi
  match i with
  | 0 | 1 | 2 | 3 => rfl
  | _+4 => omega

end ATL.Complexity.ATSStack.Oracle.Tests
