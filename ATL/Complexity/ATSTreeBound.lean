import ATL.Complexity.ATSTreeRead

/-! Any supplied upper bound on the suffix length suffices to
initialize the depth counter. A caller with no such counter can
use parse, which pays for the preliminary length pass as well. -/
namespace ATL.Complexity.ATSTree
open Encoding Guarded

variable (k p n : Nat) (w : Word)

/-- Charge the division, setup and return. -/
def known : Result (InputFormula k p) :=
  let r := aux k p (n/3) w
  ⟨r.out,r.cost+4⟩

theorem known_out (h : w.length ≤ n) : (known k p n w).out = readTree k p w := by
  simp only [known,aux_out]
  apply Option.ext
  rintro ⟨f,u⟩
  rw [readTree_iff]
  constructor
  · exact readTreeAux_sound _ _ _ _
  · rintro rfl
    apply readTreeAux_putTree
    rw [putTree_length] at h
    have := nodes_le_payload f (indexWidth p)
    omega

/-- On success only the consumed prefix is billed. -/
theorem known_success {f : InputFormula k p} {u : Word}
    (e : (known k p n w).out = some (f,u)) :
    (known k p n w).cost + 32*u.length ≤ 32*w.length := by
  simp only [known] at e ⊢
  have t := aux_paid k p (n/3) w
  unfold Paid at t
  rw [e,kept] at t
  rw [aux_out] at e
  have l := congrArg List.length (readTreeAux_sound _ _ _ _ e)
  rw [putTree_length] at l
  have : 3 ≤ f.payloadBits (indexWidth p) := by
    cases f <;> simp only [InputFormula.payloadBits] <;> omega
  omega

/-- On failure the prefix may be the entire input. The allowance
also covers incomplete tags, missing payload bits and exhausted fuel. -/
theorem known_failure (e : (known k p n w).out = none) :
    (known k p n w).cost ≤ 32*w.length+16 := by
  simp only [known] at e ⊢
  have t := aux_paid k p (n/3) w
  unfold Paid at t
  rw [e,kept] at t
  omega

/-- One complete pass computes depth fuel, with three operations
per list node and two for the terminal case. -/
def parse : Result (InputFormula k p) :=
  let d := w.length
  let r := known k p d w
  ⟨r.out,r.cost+3*d+2⟩

theorem parse_out : (parse k p w).out = readTree k p w :=
  known_out k p _ w (Nat.le_refl _)

theorem parse_linear : (parse k p w).cost + 24*kept (parse k p w).out ≤ 27*w.length+18 := by
  have h := aux_paid k p (w.length/3) w
  unfold Paid at h
  simp only [parse,known]
  omega

theorem linear : (parse k p w).cost ≤ 32*(w.length+1) := by
  have := parse_linear k p w
  omega

theorem parse_cost : (parse k p w).cost ≤ 64*(k+p+1)*(w.length+1) := by
  apply Nat.le_trans (linear k p w)
  exact Nat.mul_le_mul_right _ (by omega)

theorem roundTrip (f : InputFormula k p) (u : Word) :
    (parse k p (putTree f u)).out = some (f,u) := by
  rw [parse_out,readTree_putTree]

theorem exactRead (f : InputFormula k p) (u : Word) :
    (parse k p w).out = some (f,u) ↔ w = putTree f u := by
  rw [parse_out,readTree_iff]

end ATL.Complexity.ATSTree
