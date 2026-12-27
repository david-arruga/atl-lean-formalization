import ATL.Complexity.ImplicitChallengeGame

/-! A single complemented tableau is shared by all questions. Its first two blocks are the challenged fields. -/
namespace ATL.Complexity.Implicit.Hard
open Encoding Guarded ATSClauses

variable {m p l : Nat}

open ATSVerifier
variable {n a k H d : Nat} {V : Language} (M : Machine n a)

theorem table (dec : M.DecidesWithin (complement V) (fun n => (n+2)^d))
    (w : Word) (fit : 2*w.length+1+(p+p+k+k) ≤ H) (clock : (2*w.length+1+(p+p+k+k)+2)^d ≤ H)
    (b : Fin p → Bool) (r : Fin p) :
    ask (by omega : p+p ≤ p+p+k) (formula M H (p+p+k+k) w) b r ↔
      Cells.Both k (fun x y => V (ATSSequential.input w b r (x ++ y))) := by
  have t (x : Fin (p+p+k) → Bool) (e : history (by omega : p+p ≤ p+p+k) b r x) :
      (∀ v, Projection.fixed (p+p+k) x v → ¬CNF.Holds (formula M H (p+p+k+k) w) v) ↔
      ∀ y : Word, y.length = k → V (ATSSequential.input w b r (lastBits k x ++ y)) := by
    have u := not_congr (Projection.iff_counter M dec w fit clock x)
    simpa only [not_exists,not_and,complement,Classical.not_not,splitFields e] using u
  constructor
  · rintro ⟨x,e,g⟩
    exact ⟨lastBits k x,List.length_ofFn,(t x e).mp g⟩
  · rintro ⟨x,e,g⟩
    obtain ⟨z,rfl⟩ := Projection.vector k x e
    refine ⟨_,fields b r z,(t _ (fields b r z)).mpr ?_⟩
    rwa [tailEq]

theorem horizon (s j d N : Nat) :
    let l := 2*N+1+((N+2)^s+(N+2)^s+(N+2)^j+(N+2)^j)
    let H := (N+2)^ATSSequential.exponent s (j+1) d
    l ≤ H ∧ (l+2)^d ≤ H := by
  obtain ⟨h,c⟩ := ATSSequential.horizon s (j+1) d N
  have b : (N+2)^j+(N+2)^j ≤ (N+2)^(j+1) := by
    rw [Nat.pow_succ,Nat.mul_add]
    omega
  exact ⟨by omega,Nat.le_trans (Nat.pow_le_pow_left (by omega) d) c⟩

end ATL.Complexity.Implicit.Hard
