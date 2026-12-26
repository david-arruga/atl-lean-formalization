import ATL.Complexity.ATSServiceBound

/-! The ordered log specializes the generic evaluator to concrete
queries on words. A projection of the log records exactly the words
presented to the SAT oracle, with repeats and in execution order.
This projection is for analysis and is not a second querying phase. -/
namespace ATL.Complexity.ATSService
open Encoding ATSClauses ATSOracle
variable (oracle : Oracle) (x : Source)

def history := (observe x (service oracle x)).log

def image (x : Source) (e : Event x) := request x e.coalition e.target e.state
def queries := (history oracle x).map fun e => (image x e).out
def bits := ((queries oracle x).map List.length).sum

theorem order : (history oracle x).map Event.state =
    (List.replicate (batches x x.formula) (List.finRange x.states.val)).flatten :=
  ATSOracle.history x _

theorem count :
    (queries oracle x).length = batches x x.formula * x.states.val := by
  rw [queries,List.length_map,history,invocations,run_calls]

theorem count_bound : (queries oracle x).length ≤ (size x)^3 := by
  rw [queries,List.length_map,history,invocations]
  exact call_cap ..

theorem event (e : Event x) (he : e ∈ history oracle x) :
    e.receipt = (oracle (image x e).out,(image x e).cost) ∧
    (image x e).out ∈ queries oracle x ∧
    (image x e).out = Binary.printForm (Binary.printed
      (CNF.translate (form x e.coalition e.target e.state))) ∧
    (image x e).out.length ≤ bitCap (size x) ∧
    (image x e).cost ≤ charge (size x) :=
  ⟨receipts x (service oracle x) e he,List.mem_map.mpr ⟨e,he,rfl⟩,
    request_word ..,length_bound ..,charge_bound ..⟩

/-- All receipts certify the requested predecessor, including the
intermediate approximants of fixed-point iterations. -/
theorem event_correct (h : Exact oracle) (ok : x.Valid)
    (e : Event x) (he : e ∈ history oracle x) :
    e.receipt.1 = true ↔ (x.system ok).toModel.cpre
      (InputFormula.members e.coalition) (InputFormula.members e.target) e.state :=
  event_exact x _ ok (service_exact oracle h x ok) e he

theorem bill :
    invoice x (service oracle x) = ((history oracle x).map fun e => (image x e).cost).sum :=
  invoice_eq x _

theorem bits_paid : bits oracle x ≤ invoice x (service oracle x) := by
  rw [bits,queries,List.map_map,bill]
  exact GameBounds.sum_mono _ _ _ (fun e => (image x e).paid)

theorem bits_bound : bits oracle x ≤ (size x)^3 * bitCap (size x) := by
  have h : bits oracle x ≤ (history oracle x).length * bitCap (size x) := by
    rw [bits,queries,List.map_map]
    generalize history oracle x = es
    induction es with
    | nil => simp
    | cons e es ih =>
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm]
      exact Nat.add_le_add ih (length_bound ..)
  apply Nat.le_trans h
  have := count_bound oracle x
  rw [queries,List.length_map] at this
  exact Nat.mul_le_mul_right _ this

theorem fine_bound :
    total x (service oracle x) ≤ 64*(size x+1)^4 + (size x)^3 * charge (size x) :=
  ATSOracle.total_bound x _ _ (fun c t s => charge_bound x c t s)

theorem total_bound : total x (service oracle x) ≤ 384*(size x+1)^5 := by
  apply Nat.le_trans (fine_bound oracle x)
  have e := Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.le_succ (size x)) 3)
    (quadratic (size x))
  rw [Nat.mul_left_comm _ 320,← Nat.pow_add] at e
  change (size x)^3 * charge (size x) ≤ 320*(size x+1)^5 at e
  have h : (size x+1)^4 ≤ (size x+1)^5 := Nat.pow_le_pow_right (by omega) (by decide)
  omega

theorem answer (h : Exact oracle) (ok : x.Valid) :
    (run x (view x (service oracle x))).out[x.start.val] = true ↔
      ATSOnWords.Holds (Listed.Wire.encode x) :=
  run_correct x ok _ (service_exact oracle h x ok)

end ATL.Complexity.ATSService
