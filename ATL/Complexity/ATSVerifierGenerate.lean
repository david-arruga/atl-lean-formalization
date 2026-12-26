import ATL.Complexity.ATSVerifierWrite

/-! A direct generator for all binary source words. The block
indices depend on the clock and the fixed machine. Neither the
witness nor the actual computation is used to write the formula. -/
namespace ATL.Complexity.ATSVerifier
open Circular Encoding Encoding.Guarded ATSClauses
variable {n a : Nat} (M : Machine n a)

def closing (H p : Nat) : Bill (CNF.Form (count n a H p)) :=
  prepend (finalCodes n a H) (finalBill M p) ⟨[],1⟩

def updates (H p : Nat) : Bill (CNF.Form (count n a H p)) :=
  prepend (stepCodes n a H) (transitionBill M p) (closing M H p)

def build (H p : Nat) (u : Word) : Bill (CNF.Form (count n a H p)) :=
  let d := u.length
  let c := Numbering.fin (width H)
  prepend c (initialBill M p d u false)
    (prepend c (initialBill M p d u true) (updates M H p))

def generate (H p : Nat) (w : Word) : Bill (CNF.Form (count n a H p)) :=
  let u := prefixOf w
  let b := build M H p u
  ⟨b.out,b.cost+8*(w.length+1)+3*(u.length+1)+16⟩

theorem generate_out (H p : Nat) (w : Word) :
    (generate M H p w).out = formula M H p w := by
  simp only [generate,build,formula,tableau,updates,closing]
  rw [prepend_out _ _ _ _ (initial_out M p _ false),
    prepend_out _ _ _ _ (initial_out M p _ true),
    prepend_out _ _ _ (stepClause M p) (fun _ => rfl),
    prepend_out _ _ _ (finalClause M p) (fun _ => rfl)]
  simp

theorem updates_cost (H p : Nat) :
    (updates M H p).cost ≤
      198 * ClaimGame.challenges n a H + 70 * (width H * ClaimGame.cellCount n a) + 7 := by
  have t := prepend_bound (stepCodes n a H) (transitionBill M p) (closing M H p)
    192 (fun _ => Nat.le_refl _)
  have f := prepend_bound (finalCodes n a H) (finalBill M p) ⟨[],1⟩ 64 (fun _ => Nat.le_refl _)
  unfold updates
  unfold closing at *
  dsimp only at f
  omega

theorem build_cost (H p : Nat) (u : Word) :
    (build M H p u).cost ≤
      2*((4*u.length+73)*width H) + 198 * ClaimGame.challenges n a H +
      70 * (width H * ClaimGame.cellCount n a) + 13 := by
  let c := Numbering.fin (width H)
  have t := prepend_bound c _ (updates M H p) _ (initial_bound M p u true)
  have f := prepend_bound c _ (prepend c (initialBill M p u.length u true) (updates M H p))
    _ (initial_bound M p u false)
  have k := updates_cost M H p
  dsimp only [build]
  unfold c at *
  simp only [Nat.add_assoc,Nat.reduceAdd] at t f
  omega

theorem generate_cost (H p : Nat) (w : Word) :
    (generate M H p w).cost ≤
      2*((4*(2*w.length+1)+73)*width H) + 198 * ClaimGame.challenges n a H +
      70 * (width H * ClaimGame.cellCount n a) + 14*w.length+43 := by
  have h := build_cost M H p (prefixOf w)
  rw [prefix_length] at h
  simp only [generate,prefix_length]
  omega

end ATL.Complexity.ATSVerifier
