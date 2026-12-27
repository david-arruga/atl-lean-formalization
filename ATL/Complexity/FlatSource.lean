import ATL.Complexity.ImplicitClass
import ATL.Satisfiability.FlatBoundary
import ATL.Encoding.FormulaLanguages

/-! SAT-026. Fixed powers and a single deterministic polynomial predicate
for all inputs and all three Boolean blocks. The last block can
depend on the universal one. -/
namespace ATL.Complexity
open Encoding ATSClauses

def InSigma3P (L : Language) :=
  ∃ V s j u, InP V ∧ ∀ w : Word, L w ↔
    ∃ x : Word, x.length = (w.length+2)^s ∧
      ∀ y : Word, y.length = (w.length+2)^j →
        ∃ z : Word, z.length = (w.length+2)^u ∧ V (ATSVerifier.prefixOf w ++ (x ++ y ++ z))

namespace FlatSAT

variable {p r t k : Nat}

theorem concat (x : Fin p → Bool) (y : Fin r → Bool) :
    List.ofFn (Flat.union x y) = List.ofFn x ++ List.ofFn y := by
  rw [List.ofFn_add]
  simp [Flat.union,Nat.not_lt.mpr (Nat.le_add_right p _)]

def horizonExp (s j u e : Nat) := ATSSequential.exponent (s+j) u e

theorem horizon (s j u e N : Nat) :
    let l := 2*N+1+((N+2)^s+(N+2)^j+(N+2)^u)
    let H := (N+2)^horizonExp s j u e
    l ≤ H ∧ (l+2)^e ≤ H := by
  obtain ⟨h,c⟩ := ATSSequential.horizon (s+j) u e N
  have a : (N+2)^s ≤ (N+2)^(s+j) := Nat.pow_le_pow_right (by omega) (by omega)
  have b : (N+2)^j ≤ (N+2)^(s+j) := Nat.pow_le_pow_right (by omega) (by omega)
  unfold horizonExp
  exact ⟨by omega,Nat.le_trans (Nat.pow_le_pow_left (by omega) e) c⟩

open ATSVerifier Implicit.Projection
variable {V : Language} {n a e H : Nat} (M : Machine n a)

theorem accepting (dec : M.DecidesWithin V (fun n => (n+2)^e))
    (w : Word) (fit : 2*w.length+1+(p+r+k) ≤ H) (clock : (2*w.length+1+(p+r+k)+2)^e ≤ H)
    (x : Fin p → Bool) (y : Fin r → Bool) :
    (∃ z : Word, z.length = k ∧ V (prefixOf w ++ (List.ofFn x ++ List.ofFn y ++ z))) ↔
      ∃ v, fixed (p+r) (Flat.union x y) v ∧ CNF.Holds (formula M H (p+r+k) w) v := by
  rw [iff_counter M dec w fit clock,concat]

end FlatSAT

end ATL.Complexity
