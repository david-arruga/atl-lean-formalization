import ATL.Encoding.ArrivalCommonSupport

/-! The varying menus pay individually. A singleton may be paid for by
a local reference or by one redundant inline menu, but not for free. -/
namespace ATL.Encoding.Listed.Forward.Common.Minimum.Support
variable {x : GameInput} {d : Table} (h : Support x d) (s : State x)

abbrev E := d.dict (h.key s)
abbrev slotAt (a : Player x) := (h.E s).slots (h.player a)
def reserve (a : Player x) :=
  if x.game.moveCount s a = 1 then mass (h.slotAt s a) else 0

theorem varying (a : Player x) (v : x.game.moveCount s a ≠ 1) :
    resolve (h.E s) (h.player a) = h.slotAt s a := by
  have n : x.game.moveCount s a ≤ (resolve (h.E s) (h.player a)).length := h.count s a
  unfold resolve at n ⊢
  split
  · rename_i eq
    rw [if_pos eq] at n
    change x.game.moveCount s a ≤ 1 at n
    have := x.game.moves_pos s a
    omega
  · rfl

theorem per_player (a : Player x) :
    ((entry x s).slots a).length ≤ (h.slotAt s a).length ∧
    mass ((entry x s).slots a) + h.reserve s a ≤ mass (h.slotAt s a) := by
  rw [entry,slot,reserve]
  split
  · simp [mass]
  · rename_i v
    have n := h.count s a
    have m := h.pay s a
    change x.game.moveCount s a ≤ (resolve (h.E s) (h.player a)).length at n
    change degree x s ≤ mass (resolve (h.E s) (h.player a)) at m
    rw [h.varying s a v] at n m
    rw [Nat.add_zero,arity_eq,menu_mass,FiniteCGS.length_jointProfiles]
    exact ⟨n,Nat.le_trans (Nat.le_of_eq (GameBounds.product_eq (x.rows s).menus)) m⟩

theorem shared_cost :
    (entry x s).targets.length ≤ (h.E s).targets.length +
      ((List.finRange x.players.val).map (h.reserve s)).sum := by
  by_cases v : ∃ a : Player x, x.game.moveCount s a = 1
  · obtain ⟨a,one⟩ := v
    rw [entry,shared x s a one,hit_count]
    have m : degree x s ≤ mass (resolve (h.E s) (h.player a)) := h.pay s a
    have extra := GameBounds.one_le_sum (List.finRange _) (h.reserve s) (List.mem_finRange a)
    rw [reserve,if_pos one] at extra
    rw [resolve] at m
    split at m
    · simp [mass] at m
      omega
    · exact Nat.le_trans m (Nat.le_trans extra (Nat.le_add_left _ _))
  · have no : select (row x s) = none := by
      apply List.find?_eq_none.mpr
      exact fun a _ e => v ⟨a,(arity_eq x s a).symm.trans (beq_iff_eq.mp e)⟩
    simp [entry,pack,no]

theorem row_cost :
    inlineCount (entry x s) ≤ inlineCount (h.E s) ∧ stored (entry x s) ≤ stored (h.E s) := by
  constructor
  · apply Nat.le_trans _ (inject_sum h.player h.different (fun a => ((h.E s).slots a).length))
    exact GameBounds.sum_mono _ _ _ (fun a => (h.per_player s a).1)
  · have aux (l : List (Player x)) :
        (l.map fun a => mass ((entry x s).slots a)).sum + (l.map (h.reserve s)).sum ≤
        (l.map fun a => mass (h.slotAt s a)).sum := by
      induction l with
      | nil => exact Nat.le_refl _
      | cons a l ih =>
        simp only [List.map_cons,List.sum_cons]
        have := (h.per_player s a).2
        omega
    have f := Nat.le_trans (aux (List.finRange _))
      (inject_sum h.player h.different (fun a => mass ((h.E s).slots a)))
    have := h.shared_cost s
    unfold stored
    omega

end ATL.Encoding.Listed.Forward.Common.Minimum.Support
