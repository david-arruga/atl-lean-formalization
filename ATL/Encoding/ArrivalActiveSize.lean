import ATL.Encoding.ArrivalActive

/-! Sufficient conditions for a uniform bound without sharing. -/
namespace ATL.Encoding.Listed.Forward.Active
variable (x : GameInput)

theorem entries_bound (h : Varies x) :
    x.players.val + x.states.val ≤ x.game.transitionCount := by
  apply Nat.le_trans (Nat.add_le_add_right (players x h) _)
  rw [total,GameBounds.count_eq]
  have aux (ss : List (State x)) :
      (ss.map fun s => count (x.rows s).menus).sum + ss.length ≤
      (ss.map fun s => entries (x.rows s).menus).sum := by
    induction ss with
    | nil => simp
    | cons s ss ih =>
      have := Nat.lt_of_lt_of_le Nat.lt_two_pow_self (product (x.rows s).menus)
      rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,List.length_cons]
      omega
  simpa only [List.length_finRange] using aux (List.finRange x.states.val)

private theorem small_power (n : Nat) : (n+1)^3 ≤ 8*2^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.pow_succ 2,← Nat.mul_assoc]
    cases n with
    | zero => decide
    | succ n =>
      cases n with
      | zero => decide
      | succ n =>
        cases n with
        | zero => decide
        | succ n =>
          apply Nat.le_trans _ (Nat.mul_le_mul_right 2 ih)
          simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul,
            Nat.mul_add,Nat.add_mul,Nat.mul_one]
          omega

theorem digits (n : Nat) (pos : 0 < n) : (indexWidth n)^3 ≤ 8*n := by
  unfold indexWidth
  apply Nat.le_trans (small_power _)
  apply Nat.mul_le_mul_left
  by_cases e : n-1 = 0
  · rw [e,Nat.log2_zero]; exact pos
  · exact Nat.le_trans (Nat.log2_self_le e) (Nat.sub_le ..)

theorem dense : x.players.val*x.states.val ≤ (encodeGame x).length := by
  have rowBound (s : State x) : x.players.val ≤ (x.rows s).size := by
    apply Nat.le_trans (Wire.Pull.Radix.positive_sizes (x.rows s).menus)
    unfold GameRow.size
    apply Nat.le_trans _ (Nat.le_add_right ..)
    apply Nat.le_trans _ (Nat.le_add_left ..)
    exact GameBounds.sum_mono _ _ _ (fun _ => Nat.le_succ _)
  have g := GameBounds.sum_mono (List.finRange x.states.val) _ _ rowBound
  rw [List.map_const',List.sum_replicate_nat,List.length_finRange,Nat.mul_comm] at g
  rw [encodeGame_length]
  omega

theorem width_product (h : Varies x) :
    x.players.val*indexWidth (x.states.val+x.game.transitionCount) ≤ 8*(encodeGame x).length := by
  let w := indexWidth (x.states.val+x.game.transitionCount)
  by_cases small : w ≤ x.states.val
  · have := Nat.le_trans (Nat.mul_le_mul_left _ small) (dense x)
    exact Nat.le_trans this (by omega)
  · have k := Nat.le_trans (Nat.le_trans (players x h) (width x))
      (Nat.mul_le_mul_right w (Nat.le_of_not_ge small))
    apply Nat.le_trans (Nat.mul_le_mul_right w k)
    rw [← Nat.pow_two,← Nat.pow_succ]
    have := GameBounds.joint x
    have := x.states.property
    exact Nat.le_trans (digits _ (by omega)) (Nat.mul_le_mul_left _ (by omega))

end ATL.Encoding.Listed.Forward.Active
