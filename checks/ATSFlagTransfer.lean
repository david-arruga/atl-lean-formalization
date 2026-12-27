import ATL.Complexity.ATSFlagTransfer
import ATL.Complexity.ATSFlagBound

namespace ATL.Complexity.ATSRetained.TransferTests
open Encoding ATSStack ATSPrintIndex

/- Materialize every column after each tick to avoid long closures
in the interpreter. Both normalizations are the identity. -/
private def save (s : ATSFlagScan.S) : ATSFlagScan.S :=
  let u := s.stacks .src
  let v := s.stacks .out
  let a := s.stacks .ordinal
  let b := s.stacks .temp
  ⟨s.control,fun | .src => u | .out => v | .ordinal => a | .temp => b⟩

private def copy (s : State Bool Bool Bool) : State Bool Bool Bool :=
  let u := s.stacks false
  let v := s.stacks true
  ⟨s.control,fun i => if i then v else u⟩

example (s : ATSFlagScan.S) : save s = s := by
  cases s
  apply congrArg (State.mk _)
  funext i
  cases i <;> rfl

example (s : State Bool Bool Bool) : copy s = s := by
  cases s
  apply congrArg (State.mk _)
  funext i
  cases i <;> rfl

private def execute {Q K : Type} (P : Program Q K Bool)
    (norm : State Q K Bool → State Q K Bool) (x : State Q K Bool) : Nat → State Q K Bool
  | 0 => x
  | t+1 => if (P.answer x.control).isSome then x else execute P norm (norm (P.tick x)) t

private def selection (xs : List ATSFlagScan.Row) (budget : Nat) :=
  let P := ATSFlagScan.program
  let y := execute P save (P.enter flagInput (fun _ => ATSFlagScan.bits xs)) budget
  let z := execute turn copy (turn.enter turnSource (fun _ => y.stacks .out)) budget
  if P.answer y.control == some true && turn.answer z.control == some true then
    some (z.stacks true)
  else none

private def x : ATSClauses.Instance 1 1 where
  clause _ j := (0,j == 1)
  positive := by decide

private def y : ATSSNSAT.Instance 1 1 1 where
  clause _ _ i := (.inl 0,i == 2)
  earlier _ _ _ _ h := by contradiction
  positive := by decide

#guard selection [] 1 == none
#guard selection [] 2 == some [false]
#guard selection (ATSFlagScan.clause x) 64 == none
#guard selection (ATSFlagScan.clause x) 25000 == some (Flat.ClauseScan.produce x)
#guard selection (ATSFlagScan.sequential y) 70000 == some (Flat.SequentialScan.produce y)
#guard turn.answer (turn.runFrom (reverseState false [true,false,true] []) 3).control == none
#guard (turn.runFrom (reverseState false [true,false,false] [true]) 4).stacks true ==
  [false,false,true,true]

example (h : SequentialFlags) : ATSMachineTransfer.SequentialWriter :=
  SequentialStream.writer (SequentialFlags.stream h)

example (h : BoundedFlags) : ATSMachineTransfer.BoundedWriter :=
  BoundedStream.writer (BoundedFlags.stream h)

example {L : Language} (h : SequentialFlags) (a : InDelta2P L) :
    HardWriter.Reduces L ATSOnWords.Holds := by
  obtain ⟨f,t,r⟩ := h.legal a
  exact ⟨f,t,fun w => (r w).2⟩

example {L : Language} (h : BoundedFlags) (a : InNP L) :
    HardWriter.Reduces L ATSOnWords.Pre := by
  obtain ⟨f,t,r⟩ := h.legal a
  exact ⟨f,t,fun w => (r w).2.1⟩

end ATL.Complexity.ATSRetained.TransferTests
