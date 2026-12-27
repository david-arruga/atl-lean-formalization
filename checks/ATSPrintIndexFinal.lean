import ATL.Complexity.ATSPrintIndexReductions

namespace ATL.Complexity.ATSPrintIndex.Final.Tests
open Encoding ATSStack

private def query (seq : Bool) (k d ticks : Nat) (tail : Word := [true,false]) :=
  let p := Syntax.printer seq
  let s := Syntax.syntaxPorts.load (Syntax.syntaxBase k) (unary d) tail
  let v := p.runFrom ⟨p.start,s⟩ ticks
  (p.answer v.control,v.stacks .count == unary k,v.stacks .depth == unary d,v.stacks .out)

#guard query false 0 0 50 == (some true,true,true,(ATSClauses.Emit.query 0).out ++ [true,false])
#guard query false 3 0 60 == (some true,true,true,(ATSClauses.Emit.query 3).out ++ [true,false])
#guard query true 0 0 25 == (some true,true,true,(ATSSNSAT.question 0 0 0).out ++ [true,false])
#guard query true 2 1 200 == (some true,true,true,(ATSSNSAT.question 1 1 1).out ++ [true,false])
#guard query true 4 2 300 [] == (some true,true,true,(ATSSNSAT.question 2 2 2).out)
#guard query true 1 3 500 [] == (some true,true,true,(ATSSNSAT.question 0 1 3).out)

private def r : Listed.Row 1 1 1 where
  labels := #v[true]
  moves _ := [[0]]
  positive _ := by decide

private def tableResult (tail : Word) :=
  let stream := tableInput (fun _ => r)
  let bank := tablePorts.load (tableBase 1) stream tail
  let v := tableProgram.runFrom ⟨tableProgram.start,bank⟩ 300
  (tableProgram.answer v.control,v.stacks tablePorts.src == stream,v.stacks tablePorts.dst)

#guard tableResult [] == (some true,true,[true,true,false,true,false,false])
#guard tableResult [false,true] == (some true,true,
  ((Listed.Wire.row 1 1 1 (by decide)).directory 1).bits (fun _ => r) ++ [false,true])

private def complete (t : Word) :=
  let p := machine false
  let bank := prepare 0 (fun _ => r) 0
  let v := p.runFrom ⟨p.start,Join.set dst bank t⟩ 400
  (p.answer v.control,v.stacks dst)

#guard complete [true,false] == (some true,
  output 1 1 (0 : Fin 1) ((Listed.Wire.row 1 1 1 (by decide)).bits r)
    (ATSClauses.Emit.query 0).out ++ [true,false])

example {m n : Nat} (x : ATSClauses.Instance m n) :
    Join.Push (machine false) dst (prepare (ATSClauses.encode none) (ATSClauses.row x) 0)
      (Listed.Wire.encode (ATSClauses.numbered x))
      (cost (ATSClauses.players m).length 1 (ATSClauses.states n).length (n+2) 0) := by
  rw [← ATSClauses.Emit.write_eq]
  exact clause x

example {m n p : Nat} (x : ATSSNSAT.Instance m n p) (j : Fin p) :
    Join.Push (machine true) dst
      (prepare ((ATSSNSAT.directory x).points.encode (.root j)) (ATSSNSAT.directory x).row p)
      (ATSSNSAT.word x j p)
      (cost (ATSSNSAT.players m p).length 2 (ATSSNSAT.states n p).length (n+p+2) p) := by
  rw [← ATSSNSAT.writeAt_eq]
  exact sequential x j

example : Nonempty (Listing CPU) := ⟨inferInstance⟩
example : Nonempty (Listing Tracks) := ⟨inferInstance⟩

end ATL.Complexity.ATSPrintIndex.Final.Tests
