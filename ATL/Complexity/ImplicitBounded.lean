import ATL.Complexity.ImplicitMatrix

/-! No product of menus occurs in the two witness lengths or
in the bound on one deterministic check. The quantifiers range
over all binary words up to the supplied common bound. -/
namespace ATL.Complexity.Implicit
open Encoding Guarded ToExplicit
variable {k p q : Nat} (r : Guarded.Row k p q) (c : Fin k → Bool) (u : Fin q → Bool)

def blocks (n : Nat) :=
  ∃ z : Word, z.length ≤ n ∧ ∀ v : Word, v.length ≤ n → (matrix r c u z v).out = true

theorem iff_wins {n : Nat} (b : Listed.choices r.menus ≤ n) : blocks r c u n ↔ wins r c u := by
  constructor
  · rintro ⟨z,_,h⟩
    refine ⟨profile _ z,fun y => ?_⟩
    have e := h (witness y) (Nat.le_trans (short y) b)
    rw [result,onto] at e
    exact e
  · rintro ⟨x,h⟩
    refine ⟨witness x,Nat.le_trans (short x) b,fun v _ => ?_⟩
    rw [result,onto]
    exact h _

theorem quadratic {n : Nat} (b : mass r ≤ n) (z v : Word) (a : z.length ≤ n) (d : v.length ≤ n) :
    (matrix r c u z v).cost ≤ 16*(n+1)^2 := by
  unfold mass at b
  have t := Nat.mul_le_mul (show 4*(z.length+v.length)+13 ≤ 13*(n+1) by omega)
    (show k ≤ n by omega)
  have f := Nat.mul_le_mul (show k+1 ≤ n+1 by omega)
    (show 3*r.program.size ≤ 3*(n+1) by omega)
  rw [Nat.mul_left_comm (n+1) 3] at f
  rw [Nat.mul_assoc 13] at t
  rw [Nat.pow_two]
  apply Nat.le_trans (clock ..)
  rw [Nat.mul_add (n+1) n 1,Nat.mul_one] at f ⊢
  omega

variable (s : Guarded.Input) (t : Fin s.states.val) (mask : Fin s.players.val → Bool)
  (goal : Fin s.states.val → Bool)

theorem bounded :
    (s.model.cpre (fun a => mask a = true) (fun i => goal i = true) t ↔
      blocks (s.rows t) mask goal s.units) ∧
    ∀ z v : Word, z.length ≤ s.units → v.length ≤ s.units →
      (matrix (s.rows t) mask goal z v).cost ≤ 16*(s.units+1)^2 := by
  have e := s.dimensions.2.2.2 t
  refine ⟨(predecessor s t mask goal).symm.trans (iff_wins _ _ _ ?_).symm,quadratic _ _ _ e⟩
  unfold mass at e
  omega

end ATL.Complexity.Implicit
