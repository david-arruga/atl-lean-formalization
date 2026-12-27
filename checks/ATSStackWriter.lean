import ATL.Complexity.ATSStackWriterTransfer

/-! Writer checks on empty and nonempty input, immediate halt and
post-sweep output, both terminal polarities and a freshly pushed bit. -/
namespace ATL.Complexity.ATSStack.WriterExamples
open Program

def initialCopy : Program Unit Unit Bool where
  start := ()
  answer _ := some true
  instruction q _ := (q,fun _ => .stay)
  input _ := some id

def prepend : Program Bool Unit Bool where
  start := false
  answer q := if q then some false else none
  instruction _ _ := (true,fun _ => .push false)
  input _ := some id

#guard initialCopy.observe [] 0 == some true
#guard project () id (initialCopy.run [] 0) == []
#guard project () id (initialCopy.run [false,true] 0) == [false,true]
#guard prepend.observe [] 0 == none
#guard prepend.observe [] 1 == some false
#guard project () id (prepend.run [] 1) == [false]
#guard project () id (prepend.run [true] 1) == [false,true]
#guard project () id (prepend.run [true,false] 3) == [false,true,false]
#guard Writer.clock 0 0 0 == 6
#guard Writer.clock 2 0 2 == 12
#guard Writer.clock 0 (elapsed 0 1) 1 == 12
#guard Writer.clock 2 (elapsed 2 1) 3 == 20

example : (initialCopy.printer () id).FirstHalt [] 6 ∧
    (initialCopy.printer () id).output [] 6 = [] :=
  initialCopy.exact_print () id (w := []) (i := 0) (b := true) ⟨rfl,by simp⟩

example : (prepend.printer () id).FirstHalt [] 12 ∧
    (prepend.printer () id).output [] 12 = [false] :=
  prepend.exact_print () id (w := []) (i := 1) (b := false)
    ⟨rfl,fun _ lt => by rw [Nat.lt_one_iff.mp lt]; rfl⟩

example : (prepend.printer () id).FirstHalt [true,false] 20 ∧
    (prepend.printer () id).output [true,false] 20 = [false,true,false] :=
  prepend.exact_print () id (w := [true,false]) (i := 1) (b := false)
    ⟨rfl,fun _ lt => by rw [Nat.lt_one_iff.mp lt]; rfl⟩

example : HardWriter.Timed (fun w => false :: w) := by
  apply prepend.timed () id 0
  intro w
  refine ⟨1,by simp,false,rfl,?_⟩
  change (false :: w.map id).map id = _
  simp

end ATL.Complexity.ATSStack.WriterExamples
