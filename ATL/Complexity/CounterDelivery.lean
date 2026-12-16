import ATL.Complexity.CounterKernel

/-! A complete incoming traversal consumes one block per notification
and a final test. B is an inclusive bound on addresses and values. -/
namespace ATL.Complexity.CounterDelivery
open IndexMemory IndexBuild PendingStack WordPath CounterKernel
variable {n : Nat} (g : Store) (o t : Fin n → Bool) (B : Nat)

def Small (n B : Nat) (w : Work) := ∀ i : Fin n, w.pending i.val ≤ B

theorem path (w : Work) (xs : List (Fin n)) (b j k size : Nat)
    (chain : Chain g.incoming b j xs) (cap : b ≤ B) (room : n ≤ B)
    (space : xs.length+k ≤ size) (top : size ≤ B) (small : Small n B w) :
    Path (machine g o t) B ⟨.sendRow j (xs.length+k) size,w⟩ (xs.length+1)
      ⟨.pop size,fill w k xs⟩ := by
  induction xs generalizing w b j with
  | nil =>
    rw [Chain] at chain
    subst j
    exact .step rfl ⟨space,top⟩ (.refl _)
  | cons x xs ih =>
    rw [Chain] at chain
    cases j with
    | zero => omega
    | succ j =>
      have f := limit chain.2.2.2
      have e := chain.2.2.1
      rw [List.length_cons] at space ⊢
      refine .step rfl ?_ ?_
      · change j+1 ≤ B ∧ g.incoming.link (j+1) ≤ B ∧ 0 < xs.length+1+k ∧
          xs.length+1+k ≤ size ∧ size ≤ B ∧ g.incoming.item (j+1) < n ∧ n ≤ B ∧
          w.pending (g.incoming.item (j+1)) ≤ B
        rw [e]
        have := small x
        omega
      · change Path (machine g o t) B ⟨.sendRow (g.incoming.link (j+1)) (xs.length+1+k-1) size,
          send w (xs.length+1+k) (g.incoming.item (j+1))⟩ _ _
        rw [fill,e,show xs.length+1+k-1 = xs.length+k by omega,
          show xs.length+1+k = xs.length+k+1 by omega]
        apply ih _ _ _ chain.2.2.2 (by omega) (by omega)
        intro i
        simp only [send,put]
        have := small i
        have := small x
        split <;> omega

end ATL.Complexity.CounterDelivery
