import ATL.Complexity.ATSPrintIndexFlat
import ATL.Complexity.ATSRetainedPrint
import ATL.Complexity.ATSRetainedBind

/-! A common presentation of the retained fields, using arithmetic
indices. Each last root is the third state in the final block. -/
namespace ATL.Complexity.ATSRetained
open Encoding ATSStack ATSPrintIndex ATSPrintDimensions ATSOracleTape
variable {n a : Nat} (M : Machine n a)

def fields (seq : Bool) (m n p : Nat) (t : Word) : Stacks Final.Field Bool
  | .count => unary (if seq then m+p else m)
  | .depth => if seq then unary p else []
  | .table => t
  | .size => unary (if seq then (8*n+3)*p else 8*n+1)
  | .start => if seq then unary ((8*n+3)*(p-1)+2) else []
  | .atoms => unary (if seq then 2 else 1)
  | .players => unary ((if seq then m+p else m)+1)

def seqRows (x : ATSSNSAT.Input.Data) := Flat.table (ATSSNSAT.directory x.game).row

def oneRows {i : Nat} (f : ATSClauses.CNF.Form i) :=
  Flat.table (ATSClauses.row (ATSClauses.CNF.translate f))

theorem seqExpand (x : ATSSNSAT.Input.Data) :
    Program.route Final.pins [] (fields true x.m x.n x.p (seqRows x)) =
      Join.set Final.dst (seqBank x) [] := by
  unfold seqBank
  rw [← Final.expand]
  congr 1
  funext i
  have h : ((ATSSNSAT.directory x.game).points.encode (.root (last x))).val =
      (8*x.n+3)*(x.p-1)+2 := ATSSNSAT.root_index x.n (last x)
  cases i <;> simp only [fields,seqRows,Final.compact,if_true,ATSSNSAT.players_length,
    ATSSNSAT.states_length,Flat.streaming,h,Nat.add_sub_cancel]

theorem oneExpand {i : Nat} (f : ATSClauses.CNF.Form i) :
    Program.route Final.pins []
      (fields false (ATSClauses.CNF.variables f) (ATSClauses.CNF.count f) 1 (oneRows f)) =
      Join.set Final.dst (oneBank f) [] := by
  unfold oneBank
  rw [← Final.expand]
  congr 1
  funext i
  cases i <;> simp only [fields,oneRows,Final.compact,Bool.false_eq_true,if_false,
    ATSClauses.players_length,ATSClauses.states_length,Flat.streaming,Nat.add_sub_cancel] <;> rfl

theorem seqSuffix (s k d : Nat)
    (h : Generates s k (ATSSequential.exponent s k d) (fun w =>
      let x := levels M s k d w
      fields true x.m x.n x.p (seqRows x))) :
    Setup.Suffix s k (ATSSequential.exponent s k d) (Setup.sequential M) := by
  have g := h.route Final.pins
  simp only [seqExpand] at g
  exact Generates.suffix (Final.machine true) Final.dst g (seqPrint M s k d)

theorem oneSuffix (k d : Nat)
    (h : Generates 0 k (ATSVerifier.Family.exponent k d) (fun w =>
      let f := clauses M k d w
      fields false (ATSClauses.CNF.variables f) (ATSClauses.CNF.count f) 1 (oneRows f))) :
    Setup.Suffix 0 k (ATSVerifier.Family.exponent k d) (Setup.bounded M) := by
  have g := h.route Final.pins
  simp only [oneExpand] at g
  exact Generates.suffix (Final.machine false) Final.dst g (onePrint M k d)

end ATL.Complexity.ATSRetained
