import ATL.Complexity.ATSStackHalt

/-! Regression checks for stack editing and physical first-halt times.
The test halts positively after three ticks.
The second track starts empty and exercises a replace at depth zero. -/
namespace ATL.Complexity.ATSStack.Examples
open Program

def test : Program (Fin 5) Bool Bool where
  start := 0
  answer q := if q = 3 then some true else if q = 4 then some false else none
  input k := if k then none else some id
  instruction q c :=
    if q = 0 then (1, fun k => if k then .replace ((c false).getD true) else .pop)
    else if q = 1 then (2, fun k => if k then .push true else .push false)
    else (if c true = some true && c false = some false then 3 else 4,
      fun k => if k then .pop else .stay)

#guard (test.run [] 1).stacks false == []
#guard (test.run [] 1).stacks true == [true]
#guard (test.run [false,true] 1).stacks true == [false]
#guard (test.run [false,true] 2).stacks true == [true,false]
#guard (test.run [true,true] 2).stacks false == [false,true]
#guard (test.run [false,true] 3).stacks true == [false]
#guard (test.run [true,true] 20).stacks false == [false,true]
#guard test.observe [] 2 == none
#guard test.observe [] 3 == some true
#guard test.observe [false,true] 3 == some true
#guard test.observe [true] 4 == some true
#guard elapsed 0 3 == 21
#guard elapsed 1 3 == 21
#guard elapsed 2 3 == 27
#guard elapsed 100 0 == 0

example : test.compile.FirstHalt [] 21 true := by
  apply test.compile_first (i := 3)
  refine ⟨rfl,?_⟩
  intro i hi
  match i with
  | 0 | 1 | 2 => rfl
  | _+3 => omega

example : test.compile.FirstHalt [false,true] 27 true := by
  apply test.compile_first (i := 3)
  refine ⟨rfl,?_⟩
  intro i hi
  match i with
  | 0 | 1 | 2 => rfl
  | _+3 => omega

example (s : Stacks Bool Bool) :
    shift (fun k => if k then .pop else .push false) (before s 2) (col s 2) (col s 3) =
      col (edit (fun k => if k then .pop else .push false) s) 2 :=
  shift_col _ _ _

end ATL.Complexity.ATSStack.Examples
