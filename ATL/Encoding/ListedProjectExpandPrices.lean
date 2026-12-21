import ATL.Encoding.ListedProjectExpandPhysical

namespace ATL.Encoding.Listed.Wire.Pull.Project.Expand
open Forward Stack
variable {k p q : Nat}
open Engine (Deck waitOp)
open Feed (idleAux)

variable {u : Nat}

theorem walk_le (rs : List (Row k p u)) (e : Nat) :
    walk e rs ≤ 20*(dir rs).length+rs.length*(2*e+14) := by
  induction rs with
  | nil => simp [walk]
  | cons r rs ih =>
    rw [show walk e (r::rs) = period e r + walk e rs from rfl,
      show dir (r::rs) = rowBits r ++ dir rs from rfl,List.length_append,
      List.length_cons,Nat.succ_mul rs.length]
    have := scan_le r
    unfold period
    omega

theorem fee_le (d : Fin q → Row k p u) (i : Fin q) (B : Nat) (hq : q ≤ B) :
    fee d i ≤ 21*(dir (table d)).length+24*B^2 := by
  let rs := prefixRows d i
  have pos := Nat.lt_of_lt_of_le (Nat.zero_lt_of_lt i.isLt) hq
  have b : rs.length ≤ B := by
    simp only [rs,prefixRows,List.length_append,List.length_take,List.length_singleton]
    omega
  have g : (dir rs).length ≤ (dir (table d)).length := by
    conv => rhs; rw [splitTable d i]
    unfold dir
    rw [List.flatMap_append,List.length_append]
    exact Nat.le_add_right _ _
  have j := Nat.le_trans (Model.width_le q (Nat.zero_lt_of_lt i.isLt)).1 hq
  have z := Nat.mul_le_mul b (show 2*indexWidth q+14 ≤ 16*B by omega)
  rw [Nat.mul_left_comm B 16,← Nat.pow_two] at z
  have c : B ≤ B^2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_left _ (by omega)
  have f := walk_le rs (indexWidth q)
  unfold fee searchTime
  dsimp only
  unfold rs at *
  omega

theorem fees_le (d : Fin q → Row k p u) (is : List (Fin q)) (B : Nat) (hq : q ≤ B) :
    fees d is ≤ is.length*(21*(dir (table d)).length+24*B^2) := by
  induction is with
  | nil => simp [fees]
  | cons i is ih =>
    rw [show fees d (i::is) = fee d i + fees d is from rfl,List.length_cons,Nat.succ_mul,
      Nat.add_comm (fee d i)]
    exact Nat.add_le_add ih (fee_le d i B hq)

theorem setup_le (d : Bare.Table) (B : Nat) (hu : d.states.val ≤ B) (hq : d.keys.val ≤ B) :
    setupTime d ≤ d.players.val+d.atoms.val+50*B^2 := by
  have b := d.states.property
  have a := Prime.width_le _ _ hu
  have c := Prime.width_le _ _ hq
  have e := Nat.le_trans (Model.width_le _ d.keys.property).1 hq
  have f := Nat.le_trans (Model.width_le _ b).1 hu
  have g := Nat.mul_le_mul hu e
  have j := Nat.le_mul_of_pos_left B (show 0 < B by omega)
  unfold setupTime headerTime cost
  rw [Nat.mul_add d.states.val _ 1,Nat.mul_add d.states.val,
    Nat.mul_add d.states.val _ 1]
  rw [Nat.pow_two] at *
  omega

end ATL.Encoding.Listed.Wire.Pull.Project.Expand
