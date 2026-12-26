import ATL.Complexity.ATSOracleObserve
import ATL.Complexity.ATSOracleCorrect

/-! MC-011. Sum the adapter work of the calls in the actual
history, including repeated calls. No assumption of identical
query costs, caching, or independence of successive masks. -/
namespace ATL.Complexity.ATSOracle
open Encoding
variable (x : Source) (svc : Service x)

def invoice := ((observe x svc).log.map fun e => e.receipt.2).sum

def total := (run x (view x svc)).work + invoice x svc

theorem invoice_eq :
    invoice x svc =
      ((observe x svc).log.map fun e => (svc e.coalition e.target e.state).2).sum := by
  apply congrArg List.sum
  apply List.map_congr_left
  intro e he
  exact congrArg Prod.snd (receipts x svc e he)

theorem invoice_bound (B : Nat)
    (bound : ∀ c t s, (svc c t s).2 ≤ B) :
    invoice x svc ≤ (run x (view x svc)).calls * B := by
  rw [invoice_eq,← invocations]
  generalize (observe x svc).log = log
  induction log with
  | nil => simp
  | cons e es ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add ih (bound ..)

theorem total_bound (B : Nat)
    (bound : ∀ c t s, (svc c t s).2 ≤ B) :
    total x svc ≤ 64*(size x+1)^4 + (size x)^3 * B :=
  Nat.le_trans (Nat.add_le_add_left (invoice_bound x svc B bound) _)
    (with_adapter x (view x svc) B)

theorem event_exact (ok : x.Valid) (h : Exact x ok (view x svc)) :
    ∀ e ∈ (observe x svc).log, e.receipt.1 = true ↔
      (model x ok).cpre (InputFormula.members e.coalition)
        (InputFormula.members e.target) e.state := by
  intro e he
  rw [show e.receipt = _ from receipts x svc e he]
  exact h _ _ _

theorem answer (ok : x.Valid) (h : Exact x ok (view x svc)) :
    (observe x svc).out[x.start.val] = true ↔ ATSOnWords.Holds (Listed.Wire.encode x) := by
  rw [erasure]
  exact run_correct x ok _ h

end ATL.Complexity.ATSOracle
