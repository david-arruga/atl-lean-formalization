import ATL.Encoding.ArrivalCommonReadCost
import ATL.Encoding.ArrivalCommonComparison

/-! Complexity of *only* the compression stage in original game bits.
On a diagonal family the actual ordinary table still contains k·m
destination indices despite the shared final representation. -/
namespace ATL.Encoding.Listed.Forward.Common.Writer
open Wire.Pull.Project.Expand

theorem upper (g : Bare.Game) :
    (Bare.encode (Bare.table g)).length ≤ 14 * N g ^ 2 * indexWidth (N g) := by
  let d := Bare.table g
  let x := Bare.attach g
  have fit' := fit g
  have h : d.states.val ≤ N g := (reference_budget g).2
  have j : d.keys.val ≤ N g := show g.states.val ≤ N g by omega
  have p : 0 < N g := by have := d.keys.property; omega
  have a : d.players.val + d.atoms.val ≤ N g := show g.players.val+g.atoms.val ≤ N g by omega
  have b := Preamble.mono _ _ h
  have c := Preamble.mono _ _ j
  have w := indexWidth_pos (N g)
  have f : indexWidth (N g) ≤ N g := by
    have := Nat.log2_le_self (N g - 1); unfold indexWidth; omega
  have hdr := Nat.mul_le_mul h (Nat.le_trans c f)
  have labels := Nat.mul_le_mul j (show d.atoms.val + d.players.val ≤ N g by omega)
  have bits : dictBits d ≤ d.keys.val*(d.atoms.val+d.players.val) +
      x.game.sharedCount*(3+indexWidth d.states.val) := by
    rw [FiniteCGS.shared_exact]
    exact Shared.dict_bound x
  have words := Nat.mul_le_mul (literal_memberships g).2.1
    (show 3 + indexWidth d.states.val ≤ 4 * indexWidth (N g) by omega)
  rw [Nat.mul_left_comm] at words
  have sq : N g ≤ N g ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ p
  have large := Nat.le_mul_of_pos_right (N g ^ 2) w
  change (Bare.encode d).length ≤ _
  rw [length,Nat.mul_assoc]
  rw [← Nat.pow_two] at hdr labels
  unfold x at bits
  omega

theorem diagonal_lower (n : Nat) :
    let g := Full.exampleGame (n+1)
    N g ^ 2 * indexWidth (N g) ≤ 256 * (Bare.encode (Bare.table g)).length := by
  intro g
  let x := Bare.attach g
  let d := Bare.table g
  have a : N g = 5*(n+1)+11 := (diagonal n).1
  have b : x.game.sharedCount = (n+2)^2 := (diagonal n).2.2.2.1
  have c : d.states.val = n+3 := by
    change (Forward.output (Diagonal.game (n+1))).states.val = _
    rw [Forward.states,Diagonal.count]
    change 1+(n+1+1) = _
    omega
  have h : N g ≤ 8*(n+2) := by omega
  have w := indexWidth_pos d.states.val
  have f : indexWidth (N g) ≤ 4 * indexWidth d.states.val := by
    apply (indexWidth_le_iff ..).mpr
    refine ⟨by omega,Nat.le_trans (show N g ≤ 2^3*d.states.val by omega) ?_⟩
    apply Nat.le_trans (Nat.mul_le_mul_left _ (indexWidth_fits _))
    rw [← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have pay : x.game.sharedCount * indexWidth d.states.val ≤ dictBits d := payload_le x
  rw [b] at pay
  change _ ≤ 256 * (Bare.encode d).length
  rw [length]
  apply Nat.le_trans (Nat.mul_le_mul (Nat.pow_le_pow_left h 2) f)
  rw [Nat.mul_pow,show 8^2 = 64 by rfl,Nat.mul_assoc,Nat.mul_left_comm ((n+2)^2)]
  omega

theorem stage_tight (cutoff : Nat) :
    (∀ g, ticks (Bare.table g) ≤ 1008 * N g ^ 2 * indexWidth (N g)) ∧
    ∃ g, cutoff ≤ N g ∧ N g ^ 2 * indexWidth (N g) ≤ 128 * ticks (Bare.table g) := by
  constructor
  · intro g
    have h := Nat.le_trans (linear g) (Nat.mul_le_mul_left _ (upper g))
    rwa [← Nat.mul_assoc,← Nat.mul_assoc,show 72*14 = 1008 by rfl] at h
  · let g := Full.exampleGame (cutoff+1)
    have h : N g = 5*(cutoff+1)+11 := (diagonal cutoff).1
    refine ⟨g,by omega,?_⟩
    have a := read_bound (Bare.table g)
    have b := diagonal_lower cutoff
    dsimp only at b
    unfold g at *
    omega

end ATL.Encoding.Listed.Forward.Common.Writer
