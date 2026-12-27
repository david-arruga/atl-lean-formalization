import ATL.Complexity.ATSPrintIndexFinal

/-! Composition for the two reduction outputs. These are printer
theorems. The supplied banks include all selected addresses in
framed unary form, but no emitted formula, computed answers or
binary address fields. -/
namespace ATL.Complexity.ATSPrintIndex.Final
open Encoding ATSStack Join
variable {m n p : Nat}

section
open ATSClauses

theorem clause (x : Instance m n) :
    Push (machine false) dst (prepare (encode none) (ATSClauses.row x) 0)
      (Emit.write x).out (cost (players m).length 1 (states n).length (n+2) 0) := by
  have t := Clauses.table_out x
  have l : 8*n+1 = (states n).length := (states_length n).symm
  rw [l] at t
  have q : Frame.Writes (Syntax.printer false) Syntax.syntaxPorts
      (Syntax.syntaxBase ((players m).length-1)) (unary 0)
      (Emit.query m).out (2*m+44) := by
    rw [players_length,Nat.add_sub_cancel]
    exact Syntax.clause m
  have a := assemble false (encode none) (ATSClauses.row x) 0 (n+2)
    _ _ _ q t (by rw [players_length]; omega)
  change Push _ _ _ (putHeader (m+1) [] ++ (putHeader 1 [] ++ (putHeader (8*n+1) [] ++
    ((Emit.start n).out ++ ((Emit.tableBits x).out ++ (Emit.query m).out))))) _
  rw [Emit.start_out,← players_length,← states_length]
  exact a

end

section
open ATSSNSAT

theorem sequential (x : Instance m n p) (r : Fin p) :
    Push (machine true) dst
      (prepare ((directory x).points.encode (.root r)) (directory x).row p)
      (writeAt x r).out (cost (players m p).length 2 (states n p).length (n+p+2) p) := by
  have t := Sequential.table_out x
  have l : (8*n+3)*p = (states n p).length := (states_length n p).symm
  rw [l] at t
  have q : Frame.Writes (Syntax.printer true) Syntax.syntaxPorts
      (Syntax.syntaxBase ((players m p).length-1)) (unary p)
      (question m p p).out (Syntax.time (m+p) p) := by
    rw [players_length,Nat.add_sub_cancel]
    exact Syntax.sequential m p p
  have b : Syntax.time (m+p) p ≤ (p+1)*(6*(players m p).length+120) := by
    rw [Syntax.time,players_length,Nat.succ_mul p]
    have l : 6*(m+p+1)+120 = (6*(m+p)+91)+35 := by omega
    rw [l,Nat.mul_add p (6*(m+p)+91) 35]
    omega
  have a := assemble true ((directory x).points.encode (.root r)) (directory x).row p (n+p+2)
    _ _ _ q t b
  change Push _ _ _ (putHeader (m+p+1) [] ++ (putHeader 2 [] ++ (putHeader ((8*n+3)*p) [] ++
    (putIndex (rootPos n r) [] ++ ((Emit.rows x).out ++ (question m p p).out))))) _
  rw [root_bits x,← players_length m p,← states_length n p]
  exact a

end
end ATL.Complexity.ATSPrintIndex.Final
