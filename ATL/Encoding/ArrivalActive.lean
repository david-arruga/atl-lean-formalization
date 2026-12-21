import ATL.Encoding.ArrivalWire

/-! A player need only have a choice somewhere. This is a syntactic
condition on menu cardinalities, not a claim about strategic influence. -/
namespace ATL.Encoding.Listed.Forward.Active
variable {k : Nat} (x : GameInput)

def mark (d : Menus k) (a : Fin k) := if 1 < (d a).val then 1 else 0

def count (d : Menus k) := ((List.finRange k).map (mark d)).sum

theorem product (d : Menus k) : 2^count d ≤ entries d := by
  induction k with
  | zero => simp [count,entries]
  | succ k ih =>
    have e : count d = mark d 0 + count (tailMenus d) := by
      simp only [count,List.finRange_succ,List.map_cons,List.sum_cons,List.map_map]
      rfl
    have le : 2^mark d 0 ≤ (d 0).val := by
      unfold mark
      split
      · omega
      · exact (d 0).property
    rw [e,Nat.pow_add,entries,Nat.mul_comm]
    exact Nat.mul_le_mul (ih _) le

def Varies := ∀ a : Player x, ∃ s : State x, 1 < x.game.moveCount s a

def total := ((List.finRange x.states.val).map fun s => count (x.rows s).menus).sum

private theorem swap {α β : Type} (xs : List α) (ys : List β) (f : α → β → Nat) :
    (xs.map fun x => (ys.map (f x)).sum).sum =
      (ys.map fun y => (xs.map fun x => f x y).sum).sum := by
  induction xs with
  | nil => simp [List.map_const']
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons,ih]
    clear ih
    induction ys with
    | nil => simp
    | cons y ys ih =>
      simp only [List.map_cons,List.sum_cons] at ih ⊢
      omega

theorem players (h : Varies x) : x.players.val ≤ total x := by
  let f := fun (s : State x) => mark (x.rows s).menus
  have one (a : Player x) : 1 ≤ ((List.finRange x.states.val).map fun s => f s a).sum := by
    obtain ⟨s,e⟩ := h a
    apply Nat.le_trans _ (GameBounds.one_le_sum _ (fun t => f t a) (List.mem_finRange s))
    change 1 ≤ if 1 < x.game.moveCount s a then 1 else 0
    rw [if_pos e]
    exact Nat.le_refl _
  have g := GameBounds.sum_mono (List.finRange x.players.val) (fun _ => 1)
    (fun a => ((List.finRange x.states.val).map fun s => f s a).sum) one
  rw [← swap _ _ f,List.map_const',List.sum_replicate_nat,List.length_finRange,Nat.mul_one] at g
  exact g

theorem width : total x ≤ x.states.val * indexWidth (x.states.val+x.game.transitionCount) := by
  have cap (s : State x) : count (x.rows s).menus ≤ indexWidth (x.states.val+x.game.transitionCount) := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    apply Nat.le_trans (product _)
    apply Nat.le_trans _ (indexWidth_fits _)
    rw [GameBounds.count_eq]
    exact Nat.le_trans (GameBounds.one_le_sum _ (fun t => entries (x.rows t).menus)
      (List.mem_finRange s)) (Nat.le_add_left _ _)
  have g := GameBounds.sum_mono (List.finRange x.states.val) _ _ cap
  rw [List.map_const',List.sum_replicate_nat,List.length_finRange] at g
  exact g

end ATL.Encoding.Listed.Forward.Active
