import ATL.Complexity.ATSServiceTrace
import ATL.Complexity.ATSValidityBound

/-! MC-011. The computation on typed, possibly invalid sources.
Only the accept bit executes. The log and work functions below are
mathematical observations of that run, never additional phases. -/
namespace ATL.Complexity.ATSCheck
open Encoding ATSOracle
variable (oracle : ATSService.Oracle) (x : Listed.Source)

def validation := ATSValidity.validate x (ATSService.service oracle x)

def accept : Bool :=
  if (validation oracle x).out then
    (run x (view x (ATSService.service oracle x))).out[x.start.val]
  else false

theorem validation_iff (h : ATSService.Exact oracle) :
    (validation oracle x).out = true ↔ x.Valid :=
  ATSValidity.correct x _ (ATSService.query_iff oracle h x)

theorem correct (h : ATSService.Exact oracle) :
    accept oracle x = true ↔ ATSOnWords.Holds (Listed.Wire.encode x) := by
  unfold accept
  split
  · rename_i e
    exact ATSService.answer oracle x h ((validation_iff oracle x h).mp e)
  · rename_i e
    constructor
    · intro p; contradiction
    · rintro ⟨s,r,v,_⟩
      rw [Listed.Wire.roundTrip] at r
      cases r
      exact False.elim (e ((validation_iff oracle x h).mpr v))

def work :=
  (validation oracle x).cost + 4 +
    if (validation oracle x).out then total x (ATSService.service oracle x) else 0

def log :=
  (ATSValidity.requests x (ATSService.service oracle x)).toList ++
    if (validation oracle x).out then ATSService.history oracle x else []

def queries := (log oracle x).map fun e => (ATSService.image x e).out

theorem work_bound : work oracle x ≤ 808*(size x+1)^5 := by
  have v := ATSValidity.cost x _ _ (ATSService.service_bound oracle x)
  have q : x.states.val ≤ size x := (Listed.Wire.fits x).states
  have c := Nat.mul_le_mul_right (320*(size x+1)^2) (Nat.le_succ_of_le q)
  rw [Nat.succ_eq_add_one,Nat.mul_left_comm (size x+1) 320,← Nat.pow_succ'] at c
  change _ ≤ 320*(size x+1)^3 at c
  have t := ATSService.total_bound oracle x
  have l : (size x+1)^3 ≤ (size x+1)^5 := Nat.pow_le_pow_right (by omega) (by decide)
  have s : 1 ≤ (size x+1)^5 := Nat.one_le_pow _ _ (by omega)
  unfold work validation
  split <;> omega

theorem calls : (queries oracle x).length = x.states.val +
    if (validation oracle x).out then batches x x.formula * x.states.val else 0 := by
  rw [queries,List.length_map,log,List.length_append,ATSValidity.calls]
  split
  · rw [ATSService.history,invocations,run_calls]
  · rfl

theorem calls_bound : (queries oracle x).length ≤ size x + (size x)^3 := by
  have q : x.states.val ≤ size x := (Listed.Wire.fits x).states
  have a := ATSService.count_bound oracle x
  rw [ATSService.count] at a
  rw [calls]
  split <;> omega

end ATL.Complexity.ATSCheck
