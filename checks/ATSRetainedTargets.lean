import ATL.Complexity.ATSRetainedTargets

/-! Test the actual joint meter on raw streams. Label bits, empty
proposals and repeated destinations exercise all nesting levels. -/
namespace ATL.Complexity.ATSRetained.Tests
open Encoding ATSStack ATSPrintIndex

private def small : Listed.Row 0 1 1 where
  labels := #v[false]
  moves a := Fin.elim0 a
  positive a := Fin.elim0 a

private def larger (i : Fin 3) : Listed.Row 2 2 3 where
  labels := #v[i.val == 1, i.val != 2]
  moves a := if a.val == 0 then [[i,0,i],[]] else [[],[1]]
  positive a := by split <;> simp

private def read (seq : Bool) (w : Word) (t : Nat) : Bool × Nat × Nat × Nat :=
  let P := meter seq
  let z := P.runFrom (P.enter inlet (fun _ => w)) t
  let r := Program.route outlet [] z.stacks
  (P.answer z.control == some true,(r .count).length,(r .width).length,(r .pred).length)

#guard read false (Flat.table (fun _ => small)) 0 == (false,0,0,0)
#guard read false (Flat.table (fun _ => small)) 100 == (true,1,0,0)
#guard read true (Flat.table larger) 4800 == (true,3,2,1)
#guard fields true 2 1 3 [] .start == unary 24
#guard fields true 2 1 3 [] .size == unary 33
#guard fields true 2 1 3 [] .count == unary 5
#guard fields false 0 0 1 [] .size == [true]
#guard fields false 0 0 1 [] .start == []
#guard fields false 0 0 1 [] .depth == []

example (h : SequentialStream) : ATSMachineTransfer.SequentialWriter := h.writer
example (h : BoundedStream) : ATSMachineTransfer.BoundedWriter := h.writer
example {L : Language} (h : SequentialStream) (p : InDelta2P L) :
    HardWriter.Reduces L ATSOnWords.Holds := p.reduces h.writer
example {L : Language} (h : BoundedStream) (p : InNP L) :
    HardWriter.Reduces L ATSOnWords.Pre := ATSMachineTransfer.bounded p h.writer

end ATL.Complexity.ATSRetained.Tests
