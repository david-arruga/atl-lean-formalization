import ATL.Encoding.Skip

/-! Validate the menu directory before committing to a successor count.
Division precedes recursion. Multiplication only uses a successful suffix. -/
namespace ATL.Encoding.MenuScan
open Block

variable {k : Nat} {b n : Nat} {w r : Word}

def scan : Nat → Nat → Word → Option (Nat × Word)
  | 0, budget, w => if 0 < budget then some (1,w) else none
  | k+1, budget, w => do
    let (a,t) ← positive.read w
    if budget < a.val then none else
      let (m,u) ← scan k (budget / a.val) t
      some (m*a.val,u)

theorem sound (h : scan k b w = some (n,r)) :
    ∃ d : Menus k, w = (positive.seq k).bits d ++ r ∧ entries d = n ∧ n ≤ b := by
  induction k generalizing b w n with
  | zero =>
    rw [scan] at h
    split at h
    · cases h
      exact ⟨fun i => Fin.elim0 i,rfl,rfl,by omega⟩
    · contradiction
  | succ k ih =>
    rw [scan] at h
    simp only [bind,Option.bind_eq_some_iff] at h
    obtain ⟨⟨a,t⟩,ha,h⟩ := h
    dsimp only at h
    split at h
    · contradiction
    · obtain ⟨⟨m,u⟩,hm,e⟩ := Option.bind_eq_some_iff.mp h
      cases e
      obtain ⟨d,hd,val,fit⟩ := ih hm
      refine ⟨Fin.cases a d,?_,?_,(Nat.le_div_iff_mul_le a.property).mp fit⟩
      · rw [(positive.exactRead ..).mp ha,hd]
        simp [Block.seq,Block.transport,pair,List.append_assoc]
      · have tail : tailMenus (Fin.cases a d : Menus (k+1)) = d := funext fun i => by simp [tailMenus]
        rw [entries,tail,val]; rfl

theorem complete (d : Menus k) (fit : entries d ≤ b) (r : Word) :
    scan k b ((positive.seq k).bits d ++ r) = some (entries d,r) := by
  induction k generalizing b with
  | zero =>
    change 1 ≤ b at fit
    simp [scan,entries,Block.seq]; omega
  | succ k ih =>
    rw [entries] at fit
    have le := Nat.le_trans (Nat.le_mul_of_pos_left _ (entries_pos (tailMenus d))) fit
    have tail := ih (tailMenus d) ((Nat.le_div_iff_mul_le (d 0).property).mpr fit)
    have word : (positive.seq (k+1)).bits d ++ r =
        positive.bits (d 0) ++ ((positive.seq k).bits (tailMenus d) ++ r) :=
      List.append_assoc ..
    rw [word,scan,roundTrip]
    simp [Nat.not_lt.mpr le,tail,entries]

theorem bound (h : scan k b w = some (n,r)) : 0 < n ∧ n ≤ b ∧ r.length ≤ w.length := by
  obtain ⟨d,rfl,rfl,fit⟩ := sound h
  exact ⟨entries_pos d,fit,by simp⟩

/-- Every multiplication reached on return from a recursive call is safe,
including when a later field of the input will fail validation. -/
theorem multiply_le (a : Positive) (h : scan k (b / a.val) w = some (n,r)) :
    n * a.val ≤ b := (Nat.le_div_iff_mul_le a.property).mp (bound h).2.1

end ATL.Encoding.MenuScan
