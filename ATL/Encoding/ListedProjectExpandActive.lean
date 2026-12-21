import ATL.Encoding.ListedProjectExpandUniform
import ATL.Encoding.ArrivalActiveSize

namespace ATL.Encoding.Listed.Wire.Pull.Project.Expand.Full
open Forward
variable (x : GameInput)

theorem dense : x.players.val*x.states.val ≤ (Bare.source x).length := by
  have rowBound (s : Forward.State x) : x.players.val ≤ (x.rows s).size := by
    apply Nat.le_trans (Wire.Pull.Radix.positive_sizes (x.rows s).menus)
    unfold GameRow.size
    apply Nat.le_trans _ (Nat.le_add_right ..)
    apply Nat.le_trans _ (Nat.le_add_left ..)
    exact GameBounds.sum_mono _ _ _ (fun _ => Nat.le_succ _)
  have g := GameBounds.sum_mono (List.finRange x.states.val) _ _ rowBound
  rw [List.map_const',List.sum_replicate_nat,List.length_finRange,Nat.mul_comm] at g
  have l := congrArg List.length (Bare.input x)
  rw [List.length_append,encodeGame_length,putTree_length,List.length_nil] at l
  omega

theorem width_product (h : Active.Varies x) :
    x.players.val*indexWidth (x.states.val+x.game.transitionCount) ≤ 8*(Bare.source x).length := by
  let w := indexWidth (x.states.val+x.game.transitionCount)
  by_cases small : w ≤ x.states.val
  · have := Nat.le_trans (Nat.mul_le_mul_left _ small) (dense x)
    exact Nat.le_trans this (by omega)
  · have k := Nat.le_trans (Nat.le_trans (Active.players x h) (Active.width x))
      (Nat.mul_le_mul_right w (Nat.le_of_not_ge small))
    apply Nat.le_trans (Nat.mul_le_mul_right w k)
    rw [← Nat.pow_two,← Nat.pow_succ]
    have t := Bare.size x
    unfold Measure.units at t
    have := x.states.property
    exact Nat.le_trans (Active.digits _ (by omega)) (Nat.mul_le_mul_left _ (by omega))

/-- Syntactic activity suffices even for a varying signature.
The price is measured in ordinary model bits with no query. -/
theorem active (g : Bare.Game) (h : Active.Varies (Bare.attach g)) :
    duration g ≤ 1232*(2*(Bare.bits g).length)^3 := by
  let y := Bare.attach g
  let N := (Bare.bits g).length
  let w := indexWidth (g.states.val+y.game.transitionCount)
  have eq : Bare.source y = Bare.bits g := Bare.inputBits y
  have size : Measure.units y ≤ N := by rw [← show (Bare.source y).length = N from congrArg List.length eq]; exact Bare.size y
  have fit : g.players.val+g.atoms.val+g.states.val+y.game.transitionCount ≤ N := size
  have b : g.players.val*w ≤ 8*N := by
    have t := width_product y h
    rw [eq] at t
    exact t
  have e : (Bare.table g).states.val = g.states.val+y.game.transitionCount := Forward.states y
  apply priced g (2*N) (Nat.le_trans size (by omega))
  rw [e,Nat.mul_right_comm]
  have z : g.players.val*(3+w) ≤ 16*N := by rw [Nat.mul_add]; omega
  have t := Nat.mul_le_mul z (show y.game.transitionCount ≤ N by omega)
  rw [Nat.mul_pow,Nat.pow_two N,← Nat.mul_assoc 4,← Nat.mul_assoc]
  exact t

end ATL.Encoding.Listed.Wire.Pull.Project.Expand.Full
