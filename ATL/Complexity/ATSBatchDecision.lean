import ATL.Complexity.ATSBatch
import ATL.Complexity.ATSDecision

/-! Composition with the unchanged binary decoder and validator.
For an exact oracle the expensive fixed-point computation starts
only on valid rows. Consequently the fourth-power bound applies
to all binary words, including malformed and invalid ones.

The reason for the distinction is in the membership count.
An exact SAT answer to every validation query ensures that
accepted rows have nonempty proposals. The source then pays
for at least one state identifier per row. With arbitrary replies
an invalid table of empty proposals can reach evaluation. Even
these queries may require a blocking literal for each player and
target state. Hence decision_log keeps the query index width.
The adapter invoice excludes any internal SAT search. -/
namespace ATL.Complexity.ATSBatch
open Encoding ATSOracle ATSService

variable (oracle : Oracle) (x : Source)

def evaluation :=
  if (ATSCheck.validation oracle x).out then total x (service oracle x) else 0

theorem check_allowance :
    ATSCheck.work oracle x ≤ 424*(size x+1)^3 + evaluation oracle x := by
  have v := ATSValidity.cost x _ _ (service_bound oracle x)
  have q : x.states.val ≤ size x := (Listed.Wire.fits x).states
  have c := Nat.mul_le_mul_right (320*(size x+1)^2) (Nat.le_succ_of_le q)
  rw [Nat.succ_eq_add_one,Nat.mul_left_comm (size x+1) 320,← Nat.pow_succ'] at c
  change _ ≤ 320*(size x+1)^3 at c
  have z : 1 ≤ (size x+1)^3 := Nat.one_le_pow _ _ (by omega)
  apply Nat.add_le_add_right
  unfold ATSCheck.validation
  omega

theorem evaluation_bound (h : ATSService.Exact oracle) :
    evaluation oracle x ≤ 256*(size x+1)^4 := by
  unfold evaluation
  split
  · rename_i e
    exact total_bound x oracle ((ATSCheck.validation_iff oracle x h).mp e)
  · exact Nat.zero_le _

theorem check_work (h : ATSService.Exact oracle) :
    ATSCheck.work oracle x ≤ 680*(size x+1)^4 := by
  have e := evaluation_bound oracle x h
  have c := check_allowance oracle x
  have z : (size x+1)^3 ≤ (size x+1)^4 := Nat.pow_le_pow_right (by omega) (by decide)
  omega

theorem decision_allowance :
    ATSDecision.work oracle (Listed.Wire.encode x) ≤ 512*(size x+1)^3 + evaluation oracle x := by
  have c := check_allowance oracle x
  have d : (ATSDecode.parse (Listed.Wire.encode x)).cost ≤ 84*(size x+1)^2 :=
    ATSDecode.parse_cost _
  have z : (size x+1)^2 ≤ (size x+1)^3 := Nat.pow_le_pow_right (by omega) (by decide)
  have a : 1 ≤ (size x+1)^3 := Nat.one_le_pow _ _ (by omega)
  rw [(ATSDecision.success ..).2.2]
  omega

private theorem failed (w : Word) (e : Listed.Wire.decode w = none) :
    ATSDecision.work oracle w ≤ 88*(w.length+1)^4 := by
  have t := ATSDecode.parse_cost w
  have l : (w.length+1)^2 ≤ (w.length+1)^4 :=
    Nat.pow_le_pow_right (by omega) (by decide)
  have p : 1 ≤ (w.length+1)^4 := Nat.one_le_pow _ _ (by omega)
  rw [(ATSDecision.failure oracle w e).2.2]
  omega

theorem decision_work (h : ATSService.Exact oracle) (w : Word) :
    ATSDecision.work oracle w ≤ 768*(w.length+1)^4 := by
  cases e : Listed.Wire.decode w with
  | none => have := failed oracle w e; omega
  | some x =>
    rw [(Listed.Wire.decode_iff ..).mp e]
    change _ ≤ 768*(size x+1)^4
    have a := decision_allowance oracle x
    have b := evaluation_bound oracle x h
    have z : (size x+1)^3 ≤ (size x+1)^4 := Nat.pow_le_pow_right (by omega) (by decide)
    omega

theorem decision_log (w : Word) :
    ATSDecision.work oracle w ≤ (96*indexWidth (2*w.length+1)+792)*(w.length+1)^4 := by
  cases e : Listed.Wire.decode w with
  | none =>
    have := failed oracle w e
    rw [Nat.add_mul]
    omega
  | some x =>
    rw [(Listed.Wire.decode_iff ..).mp e]
    change _ ≤ (96*indexWidth (2*size x+1)+792)*(size x+1)^4
    have a := decision_allowance oracle x
    have b := total_log x oracle
    have z : (size x+1)^3 ≤ (size x+1)^4 := Nat.pow_le_pow_right (by omega) (by decide)
    rw [Nat.add_mul] at b ⊢
    unfold evaluation at a
    split at a <;> omega

/-- No premise on the input word. The sole hypothesis on the oracle
is correctness for the binary three-literal SAT language on all words. -/
theorem decision (h : ATSService.Exact oracle) (w : Word) :
    (ATSDecision.accept oracle w = true ↔ ATSOnWords.Holds w) ∧
    ATSDecision.work oracle w ≤ 768*(w.length+1)^4 ∧
    (ATSDecision.queries oracle w).length ≤ w.length+w.length^3 :=
  ⟨ATSDecision.correct oracle w h,decision_work oracle h w,(ATSDecision.bounds ..).2⟩

end ATL.Complexity.ATSBatch
