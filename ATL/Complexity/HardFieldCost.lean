import ATL.Complexity.HardFold

/-! A field test scans at most r literals. The two polarities in a
successor constraint each contain a copy of the bit expression. -/
namespace ATL.Complexity.HardFieldCost
open HardLogic HardNames HardField HardTriple HardRules ClaimGame
variable {p n a : Nat} (b r : Nat)
local notation "B" => (b+20)
local notation "Q" => (r*B)
local notation "U" => (r*Q)
open HardFold

theorem lit (z : Fin p) (v : Bool) : (literal z v).payloadBits b ≤ 1*B := by
  cases v <;> simp [literal,CTL.Formula.payloadBits] <;> omega

variable (hr : 1 ≤ r)
include hr

theorem levels : B ≤ Q ∧ Q ≤ U := by
  constructor
  · simpa only [Nat.one_mul] using Nat.mul_le_mul_right B hr
  · simpa only [Nat.one_mul] using Nat.mul_le_mul_right Q hr

theorem eqBits (f : Field p) (d x : Nat) (hd : d ≤ r) :
    (equals f d x).payloadBits b ≤ 4*Q :=
  all_bound b r _ _ _ 1 B (by simpa using hd) hr (Nat.le_refl _) (fun _ _ => lit b _ _)

theorem changed (f : Field p) (j : Nat) (v : Bool) (hj : j ≤ r) :
    (change f j v).payloadBits b ≤ 12*Q := by
  have h : (uniform f j v).payloadBits b ≤ 4*Q :=
    all_bound b r _ _ _ 1 B (by simpa using hj) hr (Nat.le_refl _) (fun _ _ => lit b _ _)
  have := (levels b r hr).1
  simp only [change,HardField.flip,both,imp,CTL.Formula.payloadBits]
  omega

theorem forced (g x : F p) (z : Fin p)
    (hg : g.payloadBits b ≤ 2*B) (hx : x.payloadBits b ≤ 12*Q) :
    (HardStep.force g x z).payloadBits b ≤ 34*Q := by
  have := (levels b r hr).1
  simp only [HardStep.force,both,imp,ax,CTL.Formula.payloadBits]
  omega

theorem clock (f : Field p) (d : Nat) (hd : d ≤ r) :
    (HardStep.clock f d).payloadBits b ≤ 37*U := by
  apply all_bound b r _ _ _ 34 Q (by simpa using hd) hr (levels b r hr).1
  intro j hj
  apply forced b r hr
  · simp only [top,CTL.Formula.payloadBits]
    omega
  · exact changed b r hr f j false (by simp at hj; omega)

theorem move (f : Field p) (d : Nat) (hd : d+2 ≤ r) (z : Fin p) (t : Branch) :
    (HardStep.move f d (.atom z) t).payloadBits b ≤ 37*U := by
  apply all_bound b r _ _ _ 34 Q (by simpa using hd) hr (levels b r hr).1
  intro j hj
  apply forced b r hr
  · simp only [CTL.Formula.payloadBits]
    omega
  · simp at hj
    have := (levels b r hr).1
    cases t
    · exact changed b r hr f j false (by omega)
    · simp only [CTL.Formula.payloadBits]
      omega
    · exact changed b r hr f j true (by omega)

end ATL.Complexity.HardFieldCost
