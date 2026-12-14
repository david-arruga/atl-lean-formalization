import ATL.Complexity.FiniteTape

/-! Deadlines for explicit polynomial computations and succinct exponential
computations. These lemmas bound numbers rather than writer running times. -/
namespace ATL.Complexity.Circular

def horizon (d : Nat) := 2^d - 1

def bits (n budget : Nat) := (max 1 (max n budget)).log2 + 1

theorem bits_spec (n budget : Nat) :
    max 1 (max n budget) ≤ horizon (bits n budget) ∧
    width (horizon (bits n budget)) ≤ 8 * max 1 (max n budget) := by
  let m := max 1 (max n budget)
  have hlo : 2^m.log2 ≤ m := Nat.log2_self_le (by unfold m; omega)
  have hhi : m < 2^(m.log2+1) := Nat.lt_log2_self
  change m ≤ 2^(m.log2+1) - 1 ∧ 4 * (2^(m.log2+1) - 1 + 1) ≤ 8 * m
  rw [Nat.pow_succ] at hhi ⊢
  omega

theorem bits_minimal (n budget d : Nat) (h : max 1 (max n budget) ≤ horizon d) :
    bits n budget ≤ d := by
  unfold bits
  have pos : max 1 (max n budget) ≠ 0 := by omega
  apply (Nat.log2_lt pos).mpr
  unfold horizon at h
  omega

theorem exponential_spec (n e : Nat) :
    max 1 (max n (2^e)) ≤ horizon (e+n+2) := by
  have h₁ : n < 2^n := Nat.lt_two_pow_self
  have h₂ : 2^n ≤ 2^(e+n) := Nat.pow_le_pow_right (by decide) (by omega)
  have h₃ : 2^e ≤ 2^(e+n) := Nat.pow_le_pow_right (by decide) (by omega)
  unfold horizon
  rw [Nat.pow_add (n := 2)]
  omega

end ATL.Complexity.Circular

namespace ATL.Complexity.Machine.DecidesWithin
open Circular
variable {n a : Nat} {M : Machine n a} {L : Language} {T : Nat → Nat}

theorem explicit_reports (h : M.DecidesWithin L T) (w : List Bool) :
    let H := horizon (bits w.length (T w.length))
    ((M.circle H w).Reports M H true ↔ L w) ∧ ((M.circle H w).Reports M H false ↔ ¬ L w) := by
  have := (bits_spec w.length (T w.length)).1
  exact ⟨h.circular_accepts (by omega) (by omega), h.circular_rejects (by omega) (by omega)⟩

theorem exponential_reports (h : M.DecidesWithin L T) (w : List Bool) (e : Nat)
    (bound : T w.length ≤ 2^e) :
    let H := horizon (e+w.length+2)
    ((M.circle H w).Reports M H true ↔ L w) ∧ ((M.circle H w).Reports M H false ↔ ¬ L w) := by
  have := exponential_spec w.length e
  exact ⟨h.circular_accepts (by omega) (by omega), h.circular_rejects (by omega) (by omega)⟩

end ATL.Complexity.Machine.DecidesWithin
