import ATL.Complexity.AtomCriterion

/-! Sufficient conditions for MC-006 after discharging readout and
within-row selection. There is no existence claim for the premises. -/
namespace ATL.Complexity.NavigationCriterion
open Encoding StackDriver AtomSite RowNavigation OperatorSwitch BooleanCore

def Strategic (X G U : Body) (x : GameInput) (b : Nat) :=
  ∀ c : Vector Bool x.players.val,
    Handles X.tm x (.next c) b ∧ Handles G.tm x (.always c) b ∧ Handles U.tm x (.until c) b

theorem sufficient {m n : Nat} {M : Machine m 21} {P : Machine n 21}
    {X G U : Body} (c d : Nat)
    (nav : ∀ x j a, Here x j a → Links M P x j a (c*((encodeGame x).length+2)^d))
    (ops : ∀ x, Strategic X G U x (c*((encodeGame x).length+2)^d)) :
    InP CanonicalDecision.target := by
  apply ExecutionCriterion.sufficient (d := ⟨⟨_,AtomCriterion.machine M P⟩,X,G,U⟩) (c+32) (d+3)
  intro x
  have le : c*((encodeGame x).length+2)^d ≤ (c+32)*((encodeGame x).length+2)^(d+3) :=
    Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) (by omega))
  exact ⟨fun a => AtomCriterion.polynomial x a c d (fun j => nav x j a),
    fun v => mono (ops x v).1 le,fun v => mono (ops x v).2.1 le,fun v => mono (ops x v).2.2 le⟩

end ATL.Complexity.NavigationCriterion
