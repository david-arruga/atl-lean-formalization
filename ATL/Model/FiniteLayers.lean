import ATL.Game.Basic

namespace ATL

/-- An increasing chain of regions in q states that stays stationary after
its first equality can change strictly at most q times. -/
theorem finiteLayer_stable {q : Nat} (L : Nat → Fin q → Prop)
    (increasing : ∀ n s, L n s → L (n+1) s)
    (advance : ∀ n, L n = L (n+1) → L (n+1) = L (n+2)) :
    L q = L (q+1) := by
  classical
  let states (n : Nat) := (List.finRange q).filter fun s => decide (L n s)
  have mem (n : Nat) (s : Fin q) : s ∈ states n ↔ L n s := by
    simp [states, List.mem_finRange]
  have sub (n : Nat) : (states n).Sublist (states (n + 1)) := by
    have eq : (states (n + 1)).filter (fun s => decide (L n s)) = states n := by
      unfold states
      rw [List.filter_filter]
      apply List.filter_congr
      intro s _
      by_cases h : L n s
      · simp [h, increasing n s h]
      · simp [h]
    rw [← eq]
    exact List.filter_sublist
  apply Classical.byContradiction
  intro unstable
  have persist (n d : Nat) (h : L n = L (n + 1)) : L (n + d) = L (n + d + 1) := by
    induction d with
    | zero => exact h
    | succ d ih => exact advance _ ih
  have growth (n : Nat) (hn : n ≤ q) : (states n).length < (states (n + 1)).length := by
    have ne : states n ≠ states (n + 1) := by
      intro same
      have fixed : L n = L (n + 1) := funext fun s => propext (by rw [← mem, same, mem])
      exact unstable (by simpa only [Nat.add_sub_of_le hn] using persist n (q - n) fixed)
    exact Nat.lt_of_le_of_ne (sub n).length_le (fun e => ne ((sub n).length_eq.mp e))
  have lower (n : Nat) (hn : n ≤ q + 1) : n ≤ (states n).length := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih => exact Nat.lt_of_le_of_lt (ih (by omega)) (growth n (by omega))
  have upper : (states (q + 1)).length ≤ q := by
    simpa [states] using (List.filter_sublist (p := fun s => decide (L (q + 1) s))
      (l := List.finRange q)).length_le
  have := lower (q + 1) (Nat.le_refl _)
  omega

end ATL
