import ATL.Encoding.ArrivalCommonRadixSweep

/-! Separate the player count and address width. In particular neither
is charged as a full input length in the fixed-signature comparison. -/
namespace ATL.Encoding.Listed.Forward.Common.Restricted.DirectCost
variable (x : GameInput)

def A := max x.players.val (indexWidth x.game.copies.length)
def R := A x * B x
def U := B x * R x

theorem players : x.players.val ≤ A x := Nat.le_max_left _ _
theorem address : indexWidth x.game.copies.length ≤ A x := Nat.le_max_right _ _
theorem sourceWidth : indexWidth x.states.val ≤ A x := by
  have h := Preamble.mono _ _ (Nat.le_of_lt (Ticket.start x))
  change indexWidth x.states.val ≤ indexWidth (Prime.total x) at h
  rw [Compiler.volume] at h
  exact Nat.le_trans h (address x)

theorem scales :
    0 < B x ∧ B x ≤ R x ∧ (B x)^2 ≤ U x ∧ U x ≤ (B x)^3 := by
  have h := rowFits x x.start
  have a : A x ≤ B x := Nat.max_le.mpr ⟨h.players,h.width⟩
  have e : B x ≤ R x := Nat.le_mul_of_pos_left _ (Nat.lt_of_lt_of_le x.players.property (players x))
  refine ⟨h.positive,e,?_,?_⟩
  · rw [Nat.pow_two]
    exact Nat.mul_le_mul_left _ e
  · rw [Nat.pow_succ,Nat.pow_two,Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ a)

theorem layout : U x = (B x)^2 * A x := by
  rw [U,R,Nat.pow_two,Nat.mul_assoc,Nat.mul_comm (A x)]

end ATL.Encoding.Listed.Forward.Common.Restricted.DirectCost
