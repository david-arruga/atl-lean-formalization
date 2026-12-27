import ATL.Complexity.ImplicitChallengeUntil

/-! Induction on round index. Positive dependencies retain the depth, negative dependencies consume one unit. No later answer is needed. -/
namespace ATL.Complexity.Implicit.Hard
open Encoding Guarded ATSClauses

variable {m p l : Nat}

variable (h : p+p ≤ m) (f : CNF.Form m) (z : 0 < p) (l : Nat)

theorem terminals (n : Nat) :
    win h f z l (n+1) (yes p) ∧ ¬win h f z l (n+1) (no p) := by
  rw [unfoldWin,unfoldWin _ _ _ _ n (no p),yesRow,noRow]
  simp

theorem flip (n : Nat) (r : Fin p) :
    win h f z l (n+1) (neg r) ↔ ¬win h f z l n (root r) := by
  rw [unfoldWin,negRow,negative]
  simp

theorem step (n : Nat) (r : Fin p) :
    win h f z l (n+1) (root r) ↔ force h l f r (win h f z l (n+1)) := by
  rw [unfoldWin,rootRow,positive _ _ _ _ (win h f z l (n+1))]
  simp

theorem depth (u : p+p ≤ l) (b : l ≤ m) (a : Fin p → Bool)
    (e : ∀ r, a r = true ↔ ask u f a r) (r : Fin p) (n : Nat) (d : r.val < n) :
    win (Nat.le_trans u b) f z l n (root r) ↔ a r = true := by
  let g := Nat.le_trans u b
  have t : ∀ k, ∀ i : Fin p, i.val < k → ∀ j, i.val < j →
      (win g f z l j (root i) ↔ a i = true) := by
    intro k
    induction k with
    | zero => intro i hi; omega
    | succ k ih =>
      intro i hi j hj
      cases j with
      | zero => omega
      | succ j =>
        rw [step,e]
        obtain ⟨w,v⟩ := terminals g f z l j
        refine strategic u b f ⟨w,v,fun t ht => ih t (by omega) _ (by omega),?_⟩
        intro t ht
        rw [flip,ih t (by omega) j (by omega)]
        simp
  exact t p r r.isLt n d

end ATL.Complexity.Implicit.Hard
