import ATL.Encoding.ArrivalLayerProduct

/-! Bound complete passes including erasure and rewind by the written
intermediate layers. Menu positivity is needed for paying the old layer. -/
namespace ATL.Encoding.Listed.Forward.Layer
variable {k : Nat}

theorem size (ps : List Word) :
    (stream ps).length = 2*ActionBits.size ps + ps.length := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [stream,List.flatMap_cons,List.length_append,chunk_length,ActionBits.size,
      List.map_cons,List.sum_cons,List.length_cons] at ih ⊢
    omega

theorem monotone (ps : List Word) (a : Nat) :
    (stream ps).length ≤ (expanded a ps).length := by
  induction ps with
  | nil => exact Nat.le_refl _
  | cons p ps ih =>
    simp only [expanded,stream,List.map_cons,List.flatMap_cons,List.length_append,
      chunk_length,putHeader_length] at ih ⊢
    omega

theorem blocks (ps : List Word) (a n : Nat) :
    n*(stream ps).length ≤ (stream (block ps a n)).length := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    rw [step_block,List.length_append,Nat.succ_mul,Nat.add_comm (_*_)]
    exact Nat.add_le_add (monotone _ _) (ih _)

theorem charge (ps : List Word) (n : Nat) (ne : 0 < ps.length) (pos : 0 < n) :
    cost ps n ≤ 15 * (stream (block ps 0 n)).length := by
  have t := size ps
  have u := blocks ps 0 n
  have p := Nat.le_mul_of_pos_left (stream ps).length pos
  have q := Nat.le_mul_of_pos_right n (show 0 < (stream ps).length by omega)
  have f : overhead ps ≤ 6*(stream ps).length := by unfold overhead; omega
  have g := Nat.mul_le_mul_left n f
  rw [Nat.mul_left_comm n 6] at g
  unfold cost
  omega

theorem layers (d : Menus k) :
    duration d ≤ 15 * (2*(Generate.produce d).written + (Generate.produce d).records) := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    let ps := (Generate.produce (tailMenus d)).words
    have ne : 0 < ps.length := by
      unfold ps
      rw [Generate.length]
      exact entries_pos _
    have c := charge ps _ ne (d 0).property
    rw [size] at c
    have g := ih (tailMenus d)
    rw [duration,Generate.produce]
    simp only [block,Nat.zero_add,ps] at c ⊢
    omega

end ATL.Encoding.Listed.Forward.Layer
