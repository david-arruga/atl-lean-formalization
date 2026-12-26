import ATL.Complexity.ATSValidityCost
import ATL.Complexity.ATSOracleTrace

/-! MC-011. One nonadaptive batch tests for empty intersections
on arbitrary parsed rows. The pair scan tests for non-uniqueness.
The SAT specification uses the raw row formula and contains no
premise that the input already satisfies the singleton law. -/
namespace ATL.Complexity.ATSValidity
open Encoding Encoding.Guarded Encoding.Listed.Certificate ATSOracle
variable (x : Listed.Source) (svc : Service x)

def Decides :=
  ∀ c t s, view x svc c t s = true ↔ ATSClauses.CNF.Sat
    (ATSQuery.formula (x.rows s) (fun a => c[a.val]) (fun i => t[i.val]))

def full : Team x := Vector.ofFn fun _ => true
def noneMask : Region x := Vector.ofFn fun _ => false

def requests := events x svc (full x) (noneMask x)

theorem order : (requests x svc).toList.map Event.state = List.finRange x.states.val :=
  events_order x svc _ _

theorem calls : (requests x svc).toList.length = x.states.val := Vector.length_toList

theorem missing_iff (h : Decides x svc) (s : Location x) :
    (requests x svc)[s.val].receipt.1 = true ↔ VoidRow (x.rows s) := by
  simp only [requests,events,Vector.getElem_ofFn,Fin.eta,copy_eq]
  change view x svc (full x) (noneMask x) s = true ↔ _
  rw [h]
  simpa only [full,noneMask,Vector.getElem_ofFn] using missing (x.rows s)

/-- For each request, count both mask copies, indexing, the
adapter charge, response storage and the negated answer test. -/
def passing (v : Vector (Event x) x.states.val) (s : Location x) : Bill Bool :=
  let e := v[s.val]
  ⟨!e.receipt.1,e.receipt.2+4*(x.players.val+x.states.val)+14⟩

def inhabited : Bill Bool :=
  let v := requests x svc
  let z := every (passing x v)
  ⟨z.out,z.cost+4*(x.players.val+x.states.val)+4⟩

theorem inhabited_iff (h : Decides x svc) :
    (inhabited x svc).out = true ↔ ∀ s, ¬ VoidRow (x.rows s) := by
  simp only [inhabited,every_spec,passing,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,
    missing_iff x svc h]

def validate : Bill Bool :=
  let a := inhabited x svc
  let b := distinct x
  ⟨a.out && b.out,a.cost+b.cost+1⟩

theorem correct (h : Decides x svc) :
    (validate x svc).out = true ↔ x.Valid := by
  simp only [validate,Bool.and_eq_true,inhabited_iff x svc h,distinct_iff]
  constructor
  · exact fun a s => (separate _).mpr ⟨a.1 s,a.2 s⟩
  · exact fun v => ⟨fun s => ((separate _).mp (v s)).1,
      fun s => ((separate _).mp (v s)).2⟩

end ATL.Complexity.ATSValidity
