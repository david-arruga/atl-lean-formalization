import ATL.Encoding.ArrivalWire

/-! A binary obstruction specific to expanded arrival lists. One atom,
one location and a constant query suffice. Only player zero has a choice. -/
namespace ATL.Encoding.Listed.Forward.Diagonal
open FiniteCGS

def game (n : Nat) : GameInput where
  players := ⟨n+1,Nat.succ_pos _⟩
  states := ⟨1,by decide⟩
  atoms := ⟨1,by decide⟩
  start := 0
  rows _ := {
    labels := #v[true]
    menus := fun a => ⟨if a.val = 0 then n+1 else 1, by split <;> omega⟩
    next := fun _ => 0 }
  formula := .atom 0

theorem count (n : Nat) : (game n).game.transitionCount = n+1 := Stress.entries n n

theorem input (n : Nat) : (encodeGame (game n)).length = 5*n+15 := by
  have e : entries (((game n).rows (0 : Fin 1)).menus) = n+1 := by
    have h := count n
    rw [GameBounds.count_eq] at h
    change ((List.finRange 1).map _).sum = _ at h
    rw [List.finRange_succ] at h
    exact h
  have m : ((List.finRange (game n).players.val).map fun a =>
      ((((game n).rows (0 : Fin 1)).menus a).val + 1)).sum = (n+1)+1+n*2 := by
    have ne (i : Fin n) : i.succ ≠ 0 := by intro h; have := congrArg Fin.val h; simp at this
    simp [List.finRange_succ,game,Function.comp_def,ne,List.map_const',List.sum_replicate_nat]
  rw [encodeGame_length]
  change n+1+1+(1+1)+(1+1)+1+((List.finRange 1).map fun s =>
    ((game n).rows s).size).sum + 4 = _
  rw [List.finRange_succ]
  change n+1+1+(1+1)+(1+1)+1+(((game n).rows (0 : Fin 1)).size+0) + 4 = _
  rw [GameRow.size,e,m]
  change n+1+1+(1+1)+(1+1)+1+(1+((n+1)+1+n*2)+(n+1)*1+0)+4 = _
  omega

theorem lower (n : Nat) :
    (n+1)^3 * indexWidth (1+(n+1)) ≤ (Wire.encode (output (game n))).length := by
  apply Nat.le_trans _ (payload_lower (game n))
  rw [count]
  apply Nat.mul_le_mul_right
  have h := one_state (k := n+1) (p := 1) (game n).game
  have c : @FiniteCGS.transitionCount (n+1) 1 1 (game n).game = n+1 := count n
  rw [c] at h
  apply Nat.le_trans _ (Nat.le_of_eq h.symm)
  rw [Nat.pow_succ,Nat.pow_two,Nat.mul_comm _ (n+1)]
  exact Nat.mul_le_mul_right _ (Nat.le_add_left _ _)

/-- Both the multiplier and the minimum input length are arbitrary. -/
theorem no_uniform_cube (C cutoff : Nat) :
    ∃ x : GameInput, cutoff ≤ (encodeGame x).length ∧
      C * (encodeGame x).length^3 < (Wire.encode (output x)).length := by
  let B := C * 15^3
  let n := 2^B + cutoff
  refine ⟨game n,?_,?_⟩
  · rw [input]; have hn : cutoff ≤ n := Nat.le_add_left _ _; omega
  have width : B < indexWidth (1+(n+1)) := by
    apply Nat.lt_of_not_ge
    intro h
    have e := Nat.le_trans (indexWidth_fits (1+(n+1)))
      (Nat.pow_le_pow_right (by decide : 0 < 2) h)
    unfold n at e
    omega
  apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_left C
    (Nat.pow_le_pow_left (show (encodeGame (game n)).length ≤ 15*(n+1) by rw [input]; omega) 3))
  apply Nat.lt_of_lt_of_le _ (lower n)
  rw [Nat.mul_pow, ← Nat.mul_assoc,Nat.mul_comm (C * _)]
  exact Nat.mul_lt_mul_of_pos_left width (Nat.pow_pos (Nat.succ_pos _))

end ATL.Encoding.Listed.Forward.Diagonal
