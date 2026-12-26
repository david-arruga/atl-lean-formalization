import ATL.Complexity.ATSRecountCNF
import ATL.Complexity.ATSVerifierGame

/-! MC-011. The verifier compiler pays for all repeated dimension
passes. Its image, validity promise, and original degree-six budget
are unchanged. The machine is a fixed table and H bounds the
paired input length. -/
namespace ATL.Complexity.ATSRecount
open Encoding ATSClauses ATSOnWords ATSVerifier
variable {n a : Nat} (M : Machine n a) (H p : Nat) (w : Word)

def toGame : Emit.Tape :=
  let v := generate M H p w
  Emit.extra (v.cost+2) (fromCNF v.out)

theorem game_out : (toGame M H p w).out = (ATSVerifier.toGame M H p w).out := by
  simp only [toGame,ATSVerifier.toGame,Emit.extra,fromCNF_out]

theorem game_extra :
    (toGame M H p w).cost = (ATSVerifier.toGame M H p w).cost +
      dimensionsFee (formula M H p w) := by
  dsimp only [toGame,ATSVerifier.toGame,Emit.extra]
  simp only [fromCNF_cost,generate_out,Nat.add_assoc]

variable (h : 2*w.length+1+p ≤ H)
include h

theorem game : Represents (toGame M H p w).out (HasWitness M H p w) := by
  rw [game_out]
  exact ATSVerifier.game M H p w h

theorem game_cost :
    (toGame M H p w).cost ≤ gameBudget (factor n a * (H+1)^2) := by
  obtain ⟨_,_,_,v,c,t⟩ := all_bounds M H p w h
  have b := fromCNF_dimensions _ _ v c
  dsimp only [toGame,Emit.extra,gameBudget]
  rw [generate_out]
  omega

omit h in
theorem scale_budget (b H : Nat) :
    gameBudget (b*(H+1)^2) ≤ (49*b + 21 + 65536*(2*b+1)^3)*(H+1)^6 := by
  have u : 1 ≤ (H+1)^2 := Nat.one_le_pow _ _ (by omega)
  have v : (H+1)^2 ≤ (H+1)^6 := Nat.pow_le_pow_right (by omega) (by decide)
  have l : 2*(b*(H+1)^2)+1 ≤ (2*b+1)*(H+1)^2 := by
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc]
    omega
  unfold gameBudget
  rw [Nat.add_mul,Nat.add_mul (49*_)]
  refine Nat.add_le_add (Nat.add_le_add ?_ ?_) ?_
  · rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ v)
  · exact Nat.le_mul_of_pos_right _ (by omega)
  · rw [Nat.mul_assoc 65536]
    have r := Nat.pow_le_pow_left l 3
    rw [Nat.mul_pow,← Nat.pow_mul] at r
    exact Nat.mul_le_mul_left _ r

theorem game_six :
    (toGame M H p w).cost ≤ gameFactor n a * (H+1)^6 :=
  Nat.le_trans (game_cost M H p w h) (scale_budget _ _)

theorem transfer :
    let t := toGame M H p w
    Promised t.out ∧ (Pre t.out ↔ HasWitness M H p w) ∧ (Holds t.out ↔ HasWitness M H p w) ∧
    t.out.length ≤ t.cost ∧ t.cost ≤ gameFactor n a * (H+1)^6 :=
  ⟨(game M H p w h).1,(game M H p w h).pre,(game M H p w h).2,
    (toGame M H p w).paid,game_six M H p w h⟩

end ATL.Complexity.ATSRecount
