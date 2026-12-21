import ATL.Encoding.ArrivalShared

/-! The dictionary pays for each source row once. References, labels,
initial state, signature and query are all part of this bit bound. -/
namespace ATL.Encoding.Listed.Forward.Shared

theorem ref_length (u q : Nat) (r : Fin u → Fin q) :
    ((refs u q).bits r).length = u * indexWidth q := by
  change ((List.finRange u).flatMap fun i => (Field.dest q).bits (r i)).length = _
  rw [List.length_flatMap]
  simp [Field.dest,Block.index,putIndex_length,List.map_const',List.sum_replicate_nat]

variable (x : GameInput)

theorem dict_bound :
    ((dictionary x.players x.atoms (output x).states x.states).bits (row x)).length ≤
      x.states.val*(x.atoms.val+x.players.val) +
        x.players.val*x.game.transitionCount*(3+indexWidth (output x).states.val) := by
  let c := Wire.row x.players.val x.atoms.val x.game.copies.length x.atoms.property
  have aux (ss : List (State x)) :
      (ss.flatMap fun s => c.bits (row x s)).length ≤
      ss.length*(x.atoms.val+x.players.val) +
        (ss.map fun s => (x.game.memberships s).length).sum *
        (3+indexWidth x.game.copies.length) := by
    induction ss with
    | nil => simp
    | cons s ss ih =>
      have h := (row x s).choices_le (fun j => ⟨_,resolves x s j⟩)
      rw [weight] at h
      rw [List.flatMap_cons,List.length_append,Wire.row_length,weight,
        List.length_cons,Nat.succ_mul ss.length,List.map_cons,List.sum_cons,Nat.add_mul (x.game.memberships s).length]
      rw [Nat.mul_add (x.game.memberships s).length,Nat.mul_add (x.game.memberships s).length]
      omega
  have h := aux (List.finRange x.states.val)
  rw [List.length_finRange] at h
  rw [← x.game.shared_exact]
  exact h

theorem length (d : Table) :
    (encode d).length = d.players.val + d.atoms.val + d.states.val + d.keys.val + 4 +
      indexWidth d.states.val + d.states.val * indexWidth d.keys.val +
      ((dictionary d.players d.atoms d.states d.keys).bits d.dict).length +
      d.formula.payloadBits (indexWidth d.atoms.val) := by
  simp only [encode,List.length_append,ref_length,Field.positive,Field.dest,Block.positive,
    Block.index,putHeader_length,putIndex_length,putTree_length,List.length_nil]
  omega

theorem budget :
    let N := (encodeGame x).length
    (encode (pack x)).length ≤
      3*N + N^2 + N^2 + N^2*(3+indexWidth (output x).states.val) := by
  intro N
  have fit := GameBounds.joint x
  have h := states x
  have pq : x.atoms.val+x.players.val ≤ N := by unfold N; omega
  have t : x.game.transitionCount ≤ N := by unfold N; omega
  have s : x.states.val ≤ N := by unfold N; omega
  have u : (output x).states.val ≤ N := by unfold N; omega
  have w : indexWidth (output x).states.val ≤ N := by
    have := Nat.log2_le_self ((output x).states.val-1)
    have := (output x).states.property
    unfold indexWidth
    omega
  have a := Nat.mul_le_mul u (show indexWidth x.states.val ≤ N by unfold N; omega)
  have b := Nat.mul_le_mul s pq
  have c := Nat.mul_le_mul_right (3+indexWidth (output x).states.val)
    (Nat.mul_le_mul (show x.players.val ≤ N by omega) t)
  have d := dict_bound x
  rw [length]
  simp only [pack,Nat.pow_two]
  unfold N at *
  have := indexWidth_pos x.states.val
  omega

theorem cubic : (encode (pack x)).length ≤ 9*(encodeGame x).length^3 := by
  let N := (encodeGame x).length
  have fit := GameBounds.joint x
  have pos : 0 < N := by unfold N; omega
  have w : 3 + indexWidth (output x).states.val ≤ 4*N := by
    have := Nat.log2_le_self ((output x).states.val-1)
    have := states x
    unfold indexWidth N
    omega
  have sq : N ≤ N^2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_left _ pos
  have cube : N^2 ≤ N^3 := by rw [Nat.pow_succ _ 2]; exact Nat.le_mul_of_pos_right _ pos
  have m := Nat.mul_le_mul_left (N^2) w
  rw [Nat.mul_left_comm,← Nat.pow_succ] at m
  change _ ≤ 4*N^3 at m
  apply Nat.le_trans (budget x)
  unfold N at *
  omega

end ATL.Encoding.Listed.Forward.Shared
