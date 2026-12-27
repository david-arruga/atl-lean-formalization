import ATL.Complexity.ATSPrintDimensionsTable

namespace ATL.Complexity.ATSPrintDimensions.Tests
open Encoding ATSPrintIndex ATSClauses ATSOracleTape ATSVerifier.Family

private def fitsSeq (m c p : Nat) :=
  let q := (8*c+3)*p
  let B := m+c+p+q+1
  decide (Final.cost (m+p+1) 2 q (c+p+2) p +
    tableWidth (m+p+1) 2 q q (c+p+2) ≤ 557*B^5)

private def fitsBnd (m c : Nat) :=
  let q := 8*c+1
  let B := m+c+1+q+1
  decide (Final.cost (m+1) 1 q (c+2) 0 +
    tableWidth (m+1) 1 q q (c+2) ≤ 557*B^5)

#guard fitsSeq 0 0 1
#guard fitsSeq 1 4 2
#guard fitsSeq 19 29 5
#guard fitsBnd 0 0
#guard fitsBnd 1 0
#guard fitsBnd 1 2
#guard fitsBnd 300 500

variable {n a : Nat} (M : Machine n a)

example (s k d : Nat) (w : Word) :
    let j := ATSSequential.exponent s k d
    let x := levels M s k d w
    (ATSSequential.write M s k j w).out = ATSSNSAT.reduction x.game x.positive ∧
    Final.cost (ATSSNSAT.players x.m x.p).length 2 (ATSSNSAT.states x.n x.p).length
      (x.n+x.p+2) x.p ≤ (w.length+2)^(degree n a j*5+10) :=
  ⟨(Setup.sequential_bytes M s k _ w).symm.trans (sequential_bytes M s k d w),
    Nat.le_trans (Nat.le_add_right ..) (sequential_table M s k d w)⟩

example (k d : Nat) (w : Word) :
    let j := exponent k d
    let f := clauses M k d w
    (Bounded.write M k j w).out = Listed.Wire.encode (numbered (CNF.translate f)) ∧
    (tableInput (ATSClauses.row (CNF.translate f))).length ≤
      (w.length+2)^(degree n a j*5+10) :=
  ⟨(Setup.bounded_bytes M k _ w).symm.trans (bounded_bytes M k d w),
    Nat.le_trans (Nat.le_add_left ..) (bounded_table M k d w)⟩

example (s k d : Nat) :
    let x := levels M s k d []
    x.p ≤ 2^degree n a (ATSSequential.exponent s k d) :=
  (sequential M s k d []).p

end ATL.Complexity.ATSPrintDimensions.Tests
