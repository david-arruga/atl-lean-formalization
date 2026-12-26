import ATL.Complexity.ATSOracleRun

/-! MC-011. Instrument a predecessor service answering with a
Boolean and an adapter invoice. The event stream records the
actual masks submitted to the service, in batch and state order.
Instrumentation is for analysis and is erased from run. -/
namespace ATL.Complexity.ATSOracle
open Encoding

abbrev Service (x : Source) := Team x → Region x → Location x → Bool × Nat

structure Event (x : Source) where
  coalition : Team x
  target : Region x
  state : Location x
  receipt : Bool × Nat

structure Observed (x : Source) where
  out : Region x
  log : List (Event x)

variable (x : Source) (svc : Service x)

def view : Ask x := fun c t s => (svc c t s).1

def logged (e : Event x) := e.receipt = svc e.coalition e.target e.state

def events (c : Team x) (t : Region x) : Vector (Event x) x.states.val :=
  Vector.ofFn fun s =>
    let k := copy c
    let r := copy t
    ⟨k,r,s,svc k r s⟩

def answers (v : Vector (Event x) x.states.val) : Region x :=
  Vector.ofFn fun s => v[s.val].receipt.1

theorem answers_eq (c : Team x) (t : Region x) :
    answers x (events x svc c t) = batch x (view x svc) c t := by
  apply Vector.ext
  intro i hi
  simp [answers,events,batch,view]

theorem events_order (c : Team x) (t : Region x) :
    (events x svc c t).toList.map Event.state = List.finRange x.states.val := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    rw [List.getElem_map,List.getElem_finRange]
    simp [events]

theorem events_logged (c : Team x) (t : Region x) :
    ∀ e ∈ (events x svc c t).toList, logged x svc e := by
  intro e h
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp h
  simp [events,logged]

def record (c : Team x) (g : Gate x) (seed : Region x) : Nat → Observed x
  | 0 => ⟨seed,[]⟩
  | n+1 =>
    let before := record c g seed n
    let v := events x svc c before.out
    ⟨combine x g (answers x v),before.log ++ v.toList⟩

/-- A computation consists of whole batches. The history gives
an actual state ordering and an independently checkable receipt
for each invocation. -/
structure Mirrors (r : Observed x) (a : Report x) (n : Nat) : Prop where
  out : r.out = a.out
  order : r.log.map Event.state = (List.replicate n (List.finRange x.states.val)).flatten
  valid : ∀ e ∈ r.log, logged x svc e

theorem record_mirrors (c : Team x) (g : Gate x) (seed : Region x) (n : Nat) :
    Mirrors x svc (record x svc c g seed n) (rounds x (view x svc) c g seed n) n := by
  induction n with
  | zero => exact ⟨rfl,rfl,by simp [record]⟩
  | succ n ih =>
    constructor
    · simp only [record,rounds,answers_eq,ih.out]
    · simp only [record,List.map_append,ih.order,events_order]
      rw [List.replicate_succ',List.flatten_append]
      simp
    · simp only [record,List.forall_mem_append]
      exact ⟨ih.valid,events_logged x svc c _⟩

end ATL.Complexity.ATSOracle
