import ATL.Encoding.GuardedPackedGame

/-! REP-005(1). Elide coordinates at which there is no choice.
A key with a active players has 2a+1 nodes, with a bounded by
the base-two logarithm of the number of entries in the row. -/
namespace ATL.Encoding.Guarded.Active
variable {n k : Nat}

def count : {n : Nat} → Menus n → Nat
  | 0, _ => 0
  | _+1,d => count (tailMenus d) + if (d 0).val = 1 then 0 else 1

theorem players (d : Menus n) : count d ≤ n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    have := ih (tailMenus d)
    rw [count]
    split <;> omega

theorem doubling (d : Menus n) : 2^count d ≤ entries d := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    have p := (d 0).property
    rw [count,entries,Nat.pow_add]
    refine Nat.mul_le_mul (ih _) ?_
    split <;> simp only [Nat.pow_zero,Nat.pow_one] <;> omega

theorem logarithm (d : Menus n) : count d ≤ (entries d).log2 := by
  exact Nat.le_log2 (Nat.ne_of_gt (entries_pos d)) |>.mpr (doubling d)

/-- Semantic specification, named in the ambient signature k. -/
def key : {n : Nat} → (d : Menus n) → (Fin n → Fin k) → Joint d → Guard k
  | 0, _, _, _ => .top
  | _+1,d,f,j =>
    let g := key (tailMenus d) (fun i => f i.succ) (fun i => j i.succ)
    if (d 0).val = 1 then g else .conj (.atom (f 0) (j 0).val) g

theorem size (d : Menus n) (f : Fin n → Fin k) (j : Joint d) :
    (key d f j).size = 2*count d+1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [key,count]
    have v := ih (tailMenus d) (fun i => f i.succ) (fun i => j i.succ)
    split <;> simp only [Guard.size,Nat.add_zero] <;> omega

theorem precise (d : Menus n) (f : Fin n → Fin k) (j u : Joint d)
    (v : Fin k → Nat) (e : ∀ i, v (f i) = (u i).val) :
    (key d f j).eval v = true ↔ u = j := by
  induction n with
  | zero => exact iff_of_true rfl (funext fun i => Fin.elim0 i)
  | succ n ih =>
    have t := ih (tailMenus d) (fun i => f i.succ) (fun i => j i.succ)
      (fun i => u i.succ) (fun i => e i.succ)
    constructor
    · intro h
      simp only [key] at h
      split at h
      · rename_i eq
        exact funext (Fin.cases (Fin.ext (by omega)) (fun i => congrFun (t.mp h) i))
      · simp only [Guard.eval,Bool.and_eq_true,beq_iff_eq,e] at h
        exact funext (Fin.cases (Fin.ext h.1) (fun i => congrFun (t.mp h.2) i))
    · intro h
      subst u
      simp only [key]
      split
      · exact t.mpr rfl
      · simp only [Guard.eval,Bool.and_eq_true,beq_iff_eq,e]
        exact ⟨trivial,t.mpr rfl⟩

end ATL.Encoding.Guarded.Active
