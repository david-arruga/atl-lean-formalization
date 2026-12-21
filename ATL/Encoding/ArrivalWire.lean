import ATL.Encoding.ArrivalMass

/-! Binary point-to-point translation. Reject malformed games before
translation. Bound the materialized word including labels and the query. -/
namespace ATL.Encoding.Listed.Forward
open Wire
variable (x : GameInput)

def translate (w : Word) : Option Word :=
  (decodeGame w).map fun g => encode (output g)

theorem rejected (w : Word) : translate w = none ↔ decodeGame w = none := by
  simp [translate]

theorem emitted (w v : Word) :
    translate w = some v ↔ ∃ g, w = encodeGame g ∧ v = encode (output g) := by
  simp only [translate,Option.map_eq_some_iff,decodeGame_iff,eq_comm (a := v)]

theorem answer : decideWord (encode (output x)) = some x.check := by
  apply (decide_some ..).mpr
  exact ⟨output x,valid x,rfl,x.check_correct.trans
    ((bisim x).satisfies_iff x.formula.decode (s := x.start)
      (t := (output x).start) (start x x.start).symm)⟩

theorem states : (output x).states.val = x.states.val + x.game.transitionCount :=
  x.game.length_copies

theorem payload_lower :
    x.game.membershipCount * indexWidth (x.states.val + x.game.transitionCount) ≤
      (encode (output x)).length := by
  rw [← memberships,← states,Sets.split_length,Sets.modelBits,Nat.mul_add]
  omega

theorem upper :
    let N := (encodeGame x).length
    (encode (output x)).length ≤
      (x.players.val+1)*N^2*(5+indexWidth (x.states.val+x.game.transitionCount)) +
        N^2+3*N+1 := by
  intro N
  have fit := GameBounds.joint x
  have a : x.atoms.val ≤ N := by unfold N; omega
  have q : (output x).states.val ≤ N := by rw [states]; unfold N; omega
  have w : indexWidth (output x).states.val ≤ N := by
    have := Nat.log2_le_self ((output x).states.val-1)
    have := (output x).states.property
    unfold indexWidth
    omega
  have f : x.formula.payloadBits (indexWidth x.atoms.val) ≤ N := by unfold N; omega
  have b : Sets.size (output x) ≤ (x.players.val+1)*N^2 := by
    rw [size,Nat.succ_mul,Nat.add_comm]
    rw [states] at q
    exact Nat.add_le_add (Nat.le_trans x.game.fixed_players
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left q _)))
      (Nat.le_trans q (by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_left N (by omega)))
  have l : (output x).states.val * x.atoms.val ≤ N^2 := by
    rw [Nat.pow_two]
    exact Nat.mul_le_mul q a
  rw [← states,Sets.split_length]
  have h := Nat.le_trans (Sets.upper _ (valid x) (reduced x))
    (Nat.mul_le_mul_right _ b)
  change Sets.modelBits (output x) + (x.atoms.val + 1 + (output x).states.val*x.atoms.val) +
    (indexWidth (output x).states.val + x.formula.payloadBits (indexWidth x.atoms.val)) ≤ _
  omega

theorem fixed_cubic :
    (encode (output x)).length ≤ (6*(x.players.val+1)+5)*(encodeGame x).length^3 := by
  let N := (encodeGame x).length
  have fit := GameBounds.joint x
  have pos : 0 < N := by unfold N; omega
  have w : 5 + indexWidth (x.states.val+x.game.transitionCount) ≤ 6*N := by
    have := Nat.log2_le_self (x.states.val+x.game.transitionCount-1)
    unfold indexWidth N
    omega
  have sq : N ≤ N^2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_left _ pos
  have cube : N^2 ≤ N^3 := by rw [Nat.pow_succ _ 2]; exact Nat.le_mul_of_pos_right _ pos
  apply Nat.le_trans (upper x)
  have h := Nat.mul_le_mul_left ((x.players.val+1)*N^2) w
  rw [← Nat.mul_assoc,Nat.mul_comm _ 6,← Nat.mul_assoc,
    Nat.mul_assoc (6 * _),← Nat.pow_succ] at h
  rw [Nat.add_mul _ 5]
  change _ ≤ 6*(x.players.val+1)*N^3 + 5*N^3
  change _ ≤ 6*(x.players.val+1)*N^3 at h
  unfold N at *
  omega

end ATL.Encoding.Listed.Forward
