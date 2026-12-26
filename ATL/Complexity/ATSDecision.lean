import ATL.Complexity.ATSCheck
import ATL.Complexity.ATSDecode
import ATL.Complexity.ATSSATProof

/-! MC-011. The total language on binary words. A parsing failure
makes no queries, invalid structures never enter the fixed-point
evaluator under exact answers, and valid ones use one adaptive
batch sequence after the validation batch. The indexed work counts
query generation and exchange, excluding the oracle's internal work. -/
namespace ATL.Complexity.ATSDecision
open Encoding
variable (oracle : ATSService.Oracle) (w : Word)

def accept : Bool :=
  match (ATSDecode.parse w).out with
  | none => false
  | some x => ATSCheck.accept oracle x

def work : Nat :=
  let v := ATSDecode.parse w
  v.cost+4+(match v.out with
    | none => 0
    | some x => ATSCheck.work oracle x)

def queries : List Word :=
  match (ATSDecode.parse w).out with
  | none => []
  | some x => ATSCheck.queries oracle x

theorem failure (h : Listed.Wire.decode w = none) :
    accept oracle w = false ∧ queries oracle w = [] ∧
      work oracle w = (ATSDecode.parse w).cost+4 := by
  simp only [accept,queries,work,ATSDecode.parse_out,h,Nat.add_zero,and_self]

theorem success (x : Listed.Source) :
    accept oracle (Listed.Wire.encode x) = ATSCheck.accept oracle x ∧
    queries oracle (Listed.Wire.encode x) = ATSCheck.queries oracle x ∧
    work oracle (Listed.Wire.encode x) = (ATSDecode.parse (Listed.Wire.encode x)).cost +
      4 + ATSCheck.work oracle x := by
  simp only [accept,queries,work,ATSDecode.parse_out,Listed.Wire.roundTrip,and_self]

theorem correct (h : ATSService.Exact oracle) :
    accept oracle w = true ↔ ATSOnWords.Holds w := by
  cases e : Listed.Wire.decode w with
  | none => simp [ATSOnWords.Holds,e,(failure oracle w e).1]
  | some x =>
    rw [(Listed.Wire.decode_iff ..).mp e,(success oracle x).1]
    exact ATSCheck.correct oracle x h

theorem bounds :
    work oracle w ≤ 896*(w.length+1)^5 ∧
    (queries oracle w).length ≤ w.length+w.length^3 := by
  have t := ATSDecode.parse_cost w
  have l : (w.length+1)^2 ≤ (w.length+1)^5 :=
    Nat.pow_le_pow_right (by omega) (by decide)
  have p : 1 ≤ (w.length+1)^5 := Nat.one_le_pow _ _ (by omega)
  cases e : Listed.Wire.decode w with
  | none =>
    rw [(failure oracle w e).2.2,(failure oracle w e).2.1,List.length_nil]
    exact ⟨by omega,Nat.zero_le _⟩
  | some x =>
    have v := ATSCheck.work_bound oracle x
    have q := ATSCheck.calls_bound oracle x
    rw [(Listed.Wire.decode_iff ..).mp e] at t l p ⊢
    rw [(success oracle x).2.2,(success oracle x).2.1]
    unfold ATSOracle.size at v
    exact ⟨by omega,q⟩

theorem decision (h : ATSService.Exact oracle) :
    (accept oracle w = true ↔ ATSOnWords.Holds w) ∧
    work oracle w ≤ 896*(w.length+1)^5 ∧
    (queries oracle w).length ≤ w.length+w.length^3 :=
  ⟨correct oracle w h,bounds oracle w⟩

/-- Executable reference. Its exhaustive search time is outside
the oracle-relative bound. -/
def exhaustive (w : Word) := accept ATSSAT.solve w

theorem exhaustive_iff (w : Word) : exhaustive w = true ↔ ATSOnWords.Holds w :=
  correct ATSSAT.solve w ATSSAT.solve_iff

end ATL.Complexity.ATSDecision
