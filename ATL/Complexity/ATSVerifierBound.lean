import ATL.Complexity.ATSVerifierGenerate

/-! A common quadratic envelope for the indexed generator and
the dimensions before and after the CNF translation. For each
fixed machine the coefficient is independent of the source word. -/
namespace ATL.Complexity.ATSVerifier
open Circular Encoding ATSClauses
variable {n a : Nat} (M : Machine n a)

def factor (n a : Nat) :=
  1000 + 1000*ClaimGame.cellCount n a + 1000*ClaimGame.tripleCount n a

private theorem envelope (n a s : Nat) :
    factor n a * s = 1000*s + 1000*(ClaimGame.cellCount n a*s) +
      1000*(ClaimGame.tripleCount n a*s) := by
  rw [factor,Nat.add_mul,Nat.add_mul,Nat.mul_assoc 1000,Nat.mul_assoc 1000]

private theorem scale (H b : Nat) :
    (H+1) * (width H * b) = 4 * (b * (H+1)^2) := by
  rw [width,Nat.pow_two]
  ac_rfl

private theorem linear (H : Nat) : H+1 ≤ (H+1)^2 :=
  Nat.le_self_pow (by decide) _

private theorem frame (H n a : Nat) :
    ClaimGame.claims n a H = 4 * (ClaimGame.cellCount n a * (H+1)^2) ∧
    ClaimGame.challenges n a H ≤ 4 * (ClaimGame.tripleCount n a * (H+1)^2) ∧
    width H * ClaimGame.cellCount n a ≤ 4 * (ClaimGame.cellCount n a * (H+1)^2) := by
  refine ⟨scale _ _,?_,?_⟩
  · rw [← scale]
    exact Nat.mul_le_mul_right _ (Nat.le_succ H)
  · rw [← scale]
    exact Nat.le_mul_of_pos_left _ (Nat.succ_pos H)

theorem generate_bound (H p : Nat) (w : Word) (h : 2*w.length+1+p ≤ H) :
    (generate M H p w).cost ≤ factor n a * (H+1)^2 := by
  have g := generate_cost M H p w
  have i : (4*(2*w.length+1)+73)*width H ≤ 308*(H+1)^2 := by
    refine Nat.le_trans (Nat.mul_le_mul_right _ (show 4*(2*w.length+1)+73 ≤ 77*(H+1) by omega)) ?_
    have e : 77*(H+1)*width H = (77*4)*((H+1)*(H+1)) := by unfold width; ac_rfl
    rw [e,Nat.pow_two]
    exact Nat.le_refl _
  obtain ⟨_,s,f⟩ := frame H n a
  have := linear H
  rw [envelope]
  omega

theorem dimension_bound (H p : Nat) (hp : p ≤ H) :
    count n a H p + 2*clauses n a H + literals n a H + 1 ≤ factor n a * (H+1)^2 := by
  obtain ⟨r,s,f⟩ := frame H n a
  have := linear H
  have u : width H = 4*(H+1) := rfl
  unfold count clauses literals
  rw [envelope]
  omega

theorem all_bounds (H p : Nat) (w : Word) (h : 2*w.length+1+p ≤ H) :
    let b := factor n a * (H+1)^2
    count n a H p ≤ b ∧ clauses n a H ≤ b ∧ literals n a H ≤ b ∧
    CNF.variables (formula M H p w) ≤ b ∧ CNF.count (formula M H p w) ≤ b ∧
    (generate M H p w).cost ≤ b := by
  have g := generate_bound M H p w h
  have d := dimension_bound (n:=n) (a:=a) H p (by omega)
  obtain ⟨e,f⟩ := dimensions M H p w
  dsimp only
  rw [e,f]
  omega

end ATL.Complexity.ATSVerifier
