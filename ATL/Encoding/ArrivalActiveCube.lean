import ATL.Encoding.ArrivalActiveSize
import ATL.Encoding.ArrivalSeparation

/-! No player needs a nontrivial menu at every state. Different players
can witness the condition at completely different locations. -/
namespace ATL.Encoding.Listed.Forward.Active

theorem cubic (x : GameInput) (h : Varies x) :
    (Wire.encode (output x)).length ≤ 24*(encodeGame x).length^3 := by
  let N := (encodeGame x).length
  let w := indexWidth (x.states.val+x.game.transitionCount)
  have f := GameBounds.joint x
  have pos : 0 < N := by unfold N; omega
  have k : x.players.val ≤ N := by unfold N; omega
  have a : w ≤ N := by
    have := Nat.log2_le_self (x.states.val+x.game.transitionCount-1)
    unfold w indexWidth N
    omega
  have kw : x.players.val*w ≤ 8*N := width_product x h
  have g : (x.players.val+1)*(5+w) ≤ 19*N := by
    rw [Nat.succ_mul,Nat.mul_add]
    omega
  have scale := Nat.mul_le_mul_right (N^2) g
  rw [Nat.mul_assoc, Nat.mul_comm (5+w), ← Nat.mul_assoc, Nat.mul_assoc 19,
    Nat.mul_comm N (N^2),← Nat.pow_succ] at scale
  change _ ≤ 19*N^3 at scale
  have sq : N ≤ N^2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_left _ pos
  have cube : N^2 ≤ N^3 := by rw [Nat.pow_succ _ 2]; exact Nat.le_mul_of_pos_right _ pos
  apply Nat.le_trans (upper x)
  unfold w N at *
  omega

/-- At each state one player has two actions. Both have the same effect. -/
def rotating (n : Nat) : GameInput where
  players := ⟨n+2,by omega⟩
  states := ⟨n+2,by omega⟩
  atoms := ⟨1,by decide⟩
  start := 0
  rows s := {
    labels := #v[true]
    menus := fun a => if a = s then ⟨2,by decide⟩ else ⟨1,by decide⟩
    next := fun _ => s }
  formula := .atom 0

theorem distributed (n : Nat) :
    Varies (rotating n) ∧
    ¬ ∃ s, ∀ a, 1 < (rotating n).game.moveCount s a := by
  constructor
  · intro a
    change Fin (n+2) at a
    exact ⟨a,by simp [GameInput.game,rotating]⟩
  · rintro ⟨s,h⟩
    let a : Fin (n+2) := if s.val = 0 then 1 else 0
    have ne : a ≠ s := by
      intro e
      have := congrArg Fin.val e
      unfold a at this
      split at this <;> simp_all
    have l := h a
    simp [GameInput.game,rotating,ne] at l

theorem idle (n : Nat) : ¬ Varies (Diagonal.game (n+1)) := by
  intro h
  obtain ⟨s,e⟩ := h (1 : Fin (n+2))
  simp [Diagonal.game,GameInput.game] at e

end ATL.Encoding.Listed.Forward.Active
