import ATL.Satisfiability.TreeInputCost
import ATL.Satisfiability.TreeEquality

/-! Eager successor requests on a shared signed state list. Each
descent check traverses both syntax trees and compares their sizes.
The structural equality check is charged even on strict descent. -/
namespace ATL.TreeAutomaton.Eval.Compare
open AlternatingTree
variable {n p k : Nat}

def descent (x q : Code n p) : Bill Bool :=
  let a := Prepare.nodes x.2
  let b := Prepare.nodes q.2
  let c := code x q
  ⟨decide (a.out < b.out) || c.out,a.probes + b.probes + 1 + c.probes⟩

theorem descent_out (x q : Code n p) :
    (descent x q).out =
      (decide (x.2.decode.nodeCount < q.2.decode.nodeCount) || decide (x = q)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [descent,Prepare.nodes_out,code_out,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq]

theorem descent_le {m : Nat} {x q : Code n p}
    (b : x.2.decode.nodeCount ≤ m) (h : q.2.decode.nodeCount ≤ m) :
    (descent x q).probes ≤ 2*m + 2*m + 1 + codePrice n m := by
  have u := Prepare.nodes_count x.2
  have v := Prepare.nodes_count q.2
  have w := code_le x q b
  simp only [descent]
  omega

def requestBill (qs : List (Code n p)) (q : Code n p) (t : Table (Code n p) (k^n))
    (i : Dir n k) (x : Code n p) : Bill Bool :=
  Bill.both (Bill.both (findCode qs x) (findTriple t (q,i,x))) (descent x q)

theorem request_out (f : InputFormula n p) (q : Code n p) (t : Table (Code n p) (k^n))
    (i : Dir n k) (x : Code n p) :
    (requestBill (signed f) q t i x).out = request f q t i x := by
  simp only [requestBill,Bill.both,findCode_out,findTriple_out,descent_out,request]

def requestPrice (n m d : Nat) :=
  (2*m * (codePrice n m + 1) + 1) +
    (2*m * (d * (2*m)) * (triplePrice n m + 1) + 1) +
    (2*m + 2*m + 1 + codePrice n m)

theorem request_le {f : InputFormula n p} {q : Code n p} {t : Table (Code n p) (k^n)}
    {L : Type} {ls : List L} {a : L} {x : Code n p}
    (h : q ∈ signed f) (b : x.2.decode.nodeCount ≤ f.decode.nodeCount)
    (j : (a,t) ∈ choices (signed f) ls (k^n)) (i : Dir n k) :
    (requestBill (signed f) q t i x).probes ≤ requestPrice n f.decode.nodeCount (k^n) := by
  have count : (signed f).length = 2 * f.decode.nodeCount := by
    rw [← signed_map,List.length_map,states_length]
  have u := findCode_le (f := f) (xs := signed f) (fun _ m => m) x
  have v := relation_size j
  rw [count] at u v
  apply Nat.add_le_add _ (descent_le b (signed_size h))
  apply Nat.add_le_add u
  exact Nat.le_trans (findTriple_le j (q,i,x))
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ v) _)

end ATL.TreeAutomaton.Eval.Compare
