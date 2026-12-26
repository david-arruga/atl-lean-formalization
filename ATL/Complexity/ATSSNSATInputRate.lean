import ATL.Complexity.ATSSNSATInputSize

/-! A charge per consumed bit for sequential readers. A failed parse
may incur one additional bounded charge for an incomplete field.
No charge for missing matrix cells is necessary. -/
namespace ATL.Complexity.ATSSNSAT.Input.Reader
open Encoding

variable {α : Type} {c : Reader α} {K D : Nat}

/-- A successful read pays only for its prefix. A failed read pays
for at most the available word and one malformed field. -/
structure Rate (c : Reader α) (K D : Nat) : Prop where
  positive : ∀ a, 0 < (c.bits a).length
  success : ∀ w a r, (c.run w).out = some (a,r) →
    (c.run w).cost ≤ K * (c.bits a).length
  failure : ∀ w, (c.run w).out = none → (c.run w).cost ≤ K*w.length+D

theorem Rate.takeN_success (h : Rate c K D) (k : Nat) (w : Word) (xs : List α) (r : Word)
    (e : (c.takeN k w).out = some (xs,r)) :
    (c.takeN k w).cost ≤ (K+8)*(xs.flatMap c.bits).length+2 := by
  induction k generalizing w xs with
  | zero => simp [takeN]
  | succ k ih =>
    simp only [takeN] at e ⊢
    split at e
    · contradiction
    · rename_i x t ok
      obtain ⟨⟨ys,u⟩,tail,pair⟩ := Option.map_eq_some_iff.mp e
      cases pair
      have a := h.positive x
      have b := h.success w x t ok
      have d := ih _ _ tail
      simp only [List.flatMap_cons,List.length_append,Nat.mul_add,Nat.add_mul] at d ⊢
      omega

theorem Rate.takeN_failure (h : Rate c K D) (k : Nat) (w : Word)
    (e : (c.takeN k w).out = none) :
    (c.takeN k w).cost ≤ (K+8)*w.length+D+4 := by
  induction k generalizing w with
  | zero => contradiction
  | succ k ih =>
    simp only [takeN] at e ⊢
    split at e
    · rename_i ok
      have := h.failure w ok
      simp only [Nat.add_mul]
      omega
    · rename_i x t ok
      have a := h.positive x
      have b := h.success w x t ok
      have d := ih t (Option.map_eq_none_iff.mp e)
      have s : w.length = (c.bits x).length + t.length := by
        rw [(c.exactRead ..).mp ok,List.length_append]
      simp only [s,Nat.mul_add,Nat.add_mul] at d ⊢
      omega

theorem Rate.consumed (h : Rate c K D) (xs : List α) :
    xs.length ≤ (xs.flatMap c.bits).length := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have := h.positive a
    simp only [List.flatMap_cons,List.length_append,List.length_cons]
    omega

theorem Rate.directory (h : Rate c K D) {k : Nat} (hk : 0 < k) :
    Rate (c.directory k) (K+26) (D+6) := by
  have splitLen (f : Fin k → α) :
      k ≤ ((c.directory k).bits f).length := by
    simpa only [List.flatMap_map,List.length_map,List.length_finRange,
      Reader.directory] using h.consumed ((List.finRange k).map f)
  refine ⟨fun f => Nat.lt_of_lt_of_le hk (splitLen f),?_,?_⟩
  · intro w f r e
    have read := ((c.directory k).exactRead ..).mp e
    have ok : (takeN c k w).out = some ((List.finRange k).map f,r) :=
      (takeN_iff ..).mpr ⟨by simp,by simpa only [List.flatMap_map,Reader.directory] using read⟩
    have a := h.takeN_success k w _ _ ok
    have b := splitLen f
    simp only [Reader.directory,fill,ok,List.flatMap_map,Nat.add_mul] at a b ⊢
    omega
  · intro w e
    simp only [Reader.directory,fill] at e ⊢
    split at e
    · rename_i ok
      have := h.takeN_failure k w ok
      simp only [Nat.add_mul] at this ⊢
      omega
    · rename_i xs t ok
      have len := ((takeN_iff ..).mp ok).1
      simp only [dif_pos len,reduceCtorEq] at e

theorem Rate.cost (h : Rate c K D) (w : Word) :
    (c.run w).cost ≤ K*w.length+D := by
  cases e : (c.run w).out with
  | none => exact h.failure w e
  | some v =>
    obtain ⟨a,r⟩ := v
    have b := h.success w a r e
    have le : (c.bits a).length ≤ w.length := by
      rw [(c.exactRead ..).mp e,List.length_append]
      omega
    exact Nat.le_trans b (Nat.le_trans (Nat.mul_le_mul_left K le) (Nat.le_add_right ..))

end ATL.Complexity.ATSSNSAT.Input.Reader
