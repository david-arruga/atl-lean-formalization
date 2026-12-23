import ATL.Encoding.ArrivalCommonEndToEnd

/-! Even if the initial construction were free, this compact encoding
would still have to write a destination index per complete profile.
This is a statement about one layout, independent of the schedule. -/
namespace ATL.Encoding.Listed.Forward.Common

theorem profile_floor (g : Bare.Game) :
    (Bare.attach g).game.transitionCount ≤ memberships (compact g) := by
  let x := Bare.attach g
  rw [GameBounds.count_eq]
  apply GameBounds.sum_mono (List.finRange x.states.val)
  intro s
  change degree x s ≤ stored (entry x s)
  rw [stored_count]
  split
  · exact Nat.le_add_right _ _
  · rename_i h
    have := x.players.property
    exact Nat.le_trans (Nat.le_mul_of_pos_left _ (by omega)) (Nat.le_add_left _ _)

theorem index_floor (g : Bare.Game) :
    (Bare.attach g).game.transitionCount * width (Bare.attach g) ≤
      (encode (compact g)).length := by
  rw [length]
  apply Nat.le_trans _ (Nat.le_add_left _ _)
  apply Nat.mul_le_mul (profile_floor g)
  have st : (compact g).states.val = g.states.val+(Bare.attach g).game.transitionCount :=
    states (Bare.attach g)
  rw [st]
  exact Nat.le_add_left _ _

theorem output_obstruction (C cutoff : Nat) :
    ∃ g : Bare.Game, g.players.val = 1 ∧ g.atoms.val = 1 ∧ g.states.val = 1 ∧
      cutoff ≤ N g ∧ cutoff < (Bare.attach g).game.transitionCount ∧
      C * g.states.val^2 * (Bare.attach g).game.transitionCount <
        (encode (compact g)).length := by
  let n := (2:Nat)^C+cutoff
  have big : cutoff ≤ n := Nat.le_add_left _ _
  refine ⟨Pipeline.single n,rfl,rfl,rfl,?_,?_,?_⟩
  · rw [Pipeline.inputSize]; omega
  · change cutoff < (Measure.one n).game.transitionCount
    rw [Measure.count]; omega
  · apply Nat.lt_of_lt_of_le _ (index_floor _)
    change C*1*(Measure.one n).game.transitionCount <
      (Measure.one n).game.transitionCount * indexWidth (1+(Measure.one n).game.transitionCount)
    rw [Nat.mul_one,Measure.count,Nat.mul_comm C]
    apply Nat.mul_lt_mul_of_pos_left _ (Nat.succ_pos _)
    apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    exact Nat.lt_of_lt_of_le (by unfold n; omega) (indexWidth_fits (1+(n+1)))

end ATL.Encoding.Listed.Forward.Common
