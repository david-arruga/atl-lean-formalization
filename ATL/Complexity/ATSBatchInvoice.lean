import ATL.Complexity.ATSBatchRow

/-! Sum the charges in actual execution order, preserving repeated
requests and adaptive targets. A complete batch visits each row
exactly once, including rows unreachable from the designated state. -/
namespace ATL.Complexity.ATSBatch
open Encoding ATSOracle ATSService

variable (x : Source)

def allowance :=
  (x.menuEntries + 4*x.memberships + x.states.val*fixed x) * rate x

theorem batch_sum : ((List.finRange x.states.val).map (row x)).sum = allowance x := by
  have aux (ss : List (Location x)) :
      (ss.map (row x)).sum =
        ((ss.map (fun s => Listed.choices (x.rows s).menus)).sum +
          4*(ss.map (fun s => (x.rows s).weight)).sum + ss.length*fixed x) * rate x := by
    induction ss with
    | nil => simp
    | cons s ss ih =>
      rw [List.map_cons,List.sum_cons,ih,row,← Nat.add_mul]
      apply congrArg (· * rate x)
      simp only [units,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
      omega
  rw [aux,List.length_finRange]
  rfl

theorem many (k : Nat) :
    (((List.replicate k (List.finRange x.states.val)).flatten).map (row x)).sum =
      k * allowance x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ,List.flatten_cons,List.map_append,List.sum_append,
      batch_sum,ih,Nat.succ_mul,Nat.add_comm]

variable (oracle : Oracle)

theorem ordered :
    ((ATSService.history oracle x).map (fun e => row x e.state)).sum =
      batches x x.formula * allowance x := by
  change ((ATSService.history oracle x).map (row x ∘ Event.state)).sum = _
  rw [← List.map_map,order,many]

theorem invoice_bound :
    invoice x (service oracle x) ≤ batches x x.formula * allowance x := by
  rw [bill,← ordered x oracle]
  exact GameBounds.sum_mono _ _ _ (fun e => row_bound x e.coalition e.target e.state)

theorem bits_bound : bits oracle x ≤ batches x x.formula * allowance x :=
  Nat.le_trans (bits_paid oracle x) (invoice_bound x oracle)

theorem total_aggregate :
    total x (service oracle x) ≤ x.formula.decode.nodeCount*(8*x.states.val+9) +
      batches x x.formula * (roundWork x + allowance x) + 1 := by
  rw [total,run_work,Nat.mul_add (batches x x.formula)]
  have := invoice_bound x oracle
  omega

end ATL.Complexity.ATSBatch
