import ATL.Complexity.RegionAnswer
import ATL.Complexity.BooleanCore

/-! No separate readout assumption remains. Only a uniform polynomial
implementation of the four data-dependent operations is required here. -/
namespace ATL.Complexity.ExecutionCriterion
open Encoding BooleanCore

theorem sufficient {d : Remaining} (c e : Nat)
    (ops : ∀ x, Cases d x (c*((encodeGame x).length+2)^e)) :
    InP CanonicalDecision.target := by
  refine BooleanCore.sufficient (d := d) (R := RegionAnswer.machine) (c+20) (e+2) ?_ ?_
  · intro x
    have le : c*((encodeGame x).length+2)^e ≤ (c+20)*((encodeGame x).length+2)^(e+2) :=
      Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) (by omega))
    exact ⟨fun a => mono ((ops x).atom a) le,fun a => mono ((ops x).next a) le,
      fun a => mono ((ops x).always a) le,fun a => mono ((ops x).reach a) le⟩
  · intro x r
    obtain ⟨t,l,h⟩ := RegionAnswer.readout x r
    exact ⟨t,Nat.le_trans l (Nat.mul_le_mul (by omega)
      (Nat.pow_le_pow_right (by omega) (by omega))),h⟩

end ATL.Complexity.ExecutionCriterion
