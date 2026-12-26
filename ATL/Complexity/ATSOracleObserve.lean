import ATL.Complexity.ATSOracleTrace
import ATL.Complexity.ATSOracleCost

/-! MC-011. The instrumented evaluator carries actual replies
from children into parent queries and from one fixed-point round
to the next. Erasure preserves the full truth vector. -/
namespace ATL.Complexity.ATSOracle
open Encoding
variable (x : Source) (svc : Service x)

def prior (a b : Observed x) : Observed x := ⟨b.out,a.log ++ b.log⟩

def observeTree : Tree x → Observed x
  | .atom a => ⟨Vector.ofFn (fun s => (x.rows s).labels[a.val]),[]⟩
  | .neg f =>
    let r := observeTree f
    prior x r ⟨Vector.ofFn (fun s => !r.out[s.val]),[]⟩
  | .disj f g =>
    let p := observeTree f
    let t := observeTree g
    prior x p (prior x t ⟨Vector.ofFn (fun s => p.out[s.val] || t.out[s.val]),[]⟩)
  | .next c f =>
    let r := observeTree f
    prior x r (record x svc c .step r.out 1)
  | .always c f =>
    let r := observeTree f
    prior x r (record x svc c (.keep r.out) (top x) x.states.val)
  | .until c f g =>
    let p := observeTree f
    let t := observeTree g
    prior x p (prior x t (record x svc c (.reach p.out t.out) t.out x.states.val))

def observe := observeTree x svc x.formula

theorem empty (v : Region x) : Mirrors x svc ⟨v,[]⟩ (plain x v) 0 :=
  ⟨rfl,rfl,by simp⟩

theorem preserve {r : Observed x} {a : Report x} {m : Nat}
    (h : Mirrors x svc r a m) : Mirrors x svc r (node x a) m :=
  ⟨h.out,h.order,h.valid⟩

theorem follow {r t : Observed x} {a b : Report x} {m n : Nat}
    (h : Mirrors x svc r a m) (k : Mirrors x svc t b n) :
    Mirrors x svc (prior x r t) (sequence x a b) (m+n) := by
  refine ⟨k.out,?_,?_⟩
  · simp only [prior,List.map_append,h.order,k.order,← List.flatten_append,
      List.replicate_append_replicate]
  · simp only [prior,List.forall_mem_append]
    exact ⟨h.valid,k.valid⟩

theorem observe_mirrors (f : Tree x) :
    Mirrors x svc (observeTree x svc f) (evaluate x (view x svc) f) (batches x f) := by
  induction f with
  | atom a =>
    rw [observeTree,evaluate,batches]
    exact preserve x svc (empty x svc _)
  | neg f ih =>
    rw [observeTree,evaluate,batches]
    apply preserve
    apply follow _ _ ih (n := 0)
    rw [ih.out]
    exact empty x svc _
  | disj f g ih jh =>
    rw [observeTree,evaluate,batches]
    apply preserve
    apply follow _ _ ih
    apply follow _ _ jh (n := 0)
    rw [ih.out,jh.out]
    exact empty x svc _
  | next c f ih =>
    rw [observeTree,evaluate,batches]
    apply preserve
    apply follow _ _ ih
    rw [ih.out]
    exact record_mirrors x svc _ _ _ _
  | always c f ih =>
    rw [observeTree,evaluate,batches]
    apply preserve
    apply follow _ _ ih
    rw [ih.out]
    exact record_mirrors x svc _ _ _ _
  | «until» c f g ih jh =>
    rw [observeTree,evaluate,batches,Nat.add_assoc]
    apply preserve
    apply follow _ _ ih
    apply follow _ _ jh
    rw [ih.out,jh.out]
    exact record_mirrors x svc _ _ _ _

theorem erasure : (observe x svc).out = (run x (view x svc)).out :=
  (observe_mirrors x svc x.formula).out

theorem history :
    (observe x svc).log.map Event.state =
      (List.replicate (batches x x.formula) (List.finRange x.states.val)).flatten :=
  (observe_mirrors x svc x.formula).order

theorem invocations : (observe x svc).log.length = (run x (view x svc)).calls := by
  rw [← List.length_map (f := Event.state),history,run_calls]
  simp [List.length_flatten,List.sum_replicate_nat]

theorem receipts : ∀ e ∈ (observe x svc).log, logged x svc e :=
  (observe_mirrors x svc x.formula).valid

end ATL.Complexity.ATSOracle
