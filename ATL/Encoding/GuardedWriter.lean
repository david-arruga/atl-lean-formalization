import ATL.Encoding.GuardedBudget

/-! The tariff for producing the explicit word is affine in the
number of entries when the dimensions and indexed input size are
held fixed. This separates profile enumeration from the size bound
on a renumbered program. -/
namespace ATL.Encoding.Guarded.Input
open ToExplicit Listed.Forward

variable (x : Input)

private theorem row_affine (i : Fin x.states.val) :
    (wireRow (x.rows i)).cost ≤
      70*((x.players.val+x.atoms.val+x.states.val+1)*(x.units+1))*entries (x.rows i).menus := by
  let k := x.players.val
  let p := x.atoms.val
  let q := x.states.val
  let d := k+p+q
  let r := x.rows i
  let m := entries r.menus
  let u := x.units
  have pm : 0 < m := entries_pos _
  have du : d ≤ u := Nat.le_add_right ..
  have mu : k + Listed.choices r.menus + r.program.size ≤ u := x.dimensions.2.2.2 i
  have zu := Nat.le_mul_of_pos_right (u+1) pm
  have mat : (materialize r).cost ≤ 22*((d+1)*(u+1))*m := by
    have a := Nat.mul_le_mul_right m (show k+1 ≤ u+1 by omega)
    have b := Nat.mul_le_mul_right m (show 3*r.program.size+3 ≤ 3*(u+1) by omega)
    rw [Nat.mul_assoc 3] at b
    have w : 12*((k+1)*m) + 5*k + ((3*r.program.size+3)*m+1) + 1 ≤ 22*((u+1)*m) := by
      omega
    apply Nat.le_trans (materialize_le r)
    have h := Nat.mul_le_mul (show k+1 ≤ d+1 by omega) w
    simpa only [price,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using h
  have ser : 16*(q+1)*((wireRow r).out.length+1) ≤ 48*((d+1)*(u+1))*m := by
    have a := Nat.mul_le_mul_right m (Nat.le_trans (width_le q) (show q+1 ≤ u+1 by omega))
    rw [Nat.mul_comm (indexWidth q)] at a
    have b : (wireRow r).out.length + 1 ≤ 3*((u+1)*m) := by
      rw [row_length]
      change p+(Listed.choices r.menus+k)+m*indexWidth q+1 ≤ _
      omega
    have h := Nat.mul_le_mul (show 16*(q+1) ≤ 16*(d+1) by omega) b
    rw [show 48 = 16*3 by decide]
    simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using h
  rw [Nat.mul_assoc 22] at mat
  rw [Nat.mul_assoc 48] at ser
  change (materialize r).cost + 16*(q+1)*((wireRow r).out.length+1) ≤ 70*((d+1)*(u+1))*m
  rw [Nat.mul_assoc 70]
  omega

theorem write_affine :
    x.write.cost ≤ 128*((x.players.val+x.atoms.val+x.states.val+1)*(x.units+1))*
      ((Bare.attach x.explicit).game.transitionCount+1) := by
  let d := x.players.val+x.atoms.val+x.states.val
  let z := (d+1)*(x.units+1)
  have du : d ≤ x.units := Nat.le_add_right ..
  have pre : 16*(x.states.val+1)*(x.prefixBits.length+1) ≤ 80*z := by
    have w := width_le x.states.val
    have a : x.prefixBits.length+1 ≤ 5*(x.units+1) := by rw [prefix_length]; omega
    have h := Nat.mul_le_mul (show 16*(x.states.val+1) ≤ 16*(d+1) by omega) a
    rw [show 80 = 16*5 by decide]
    simpa only [z,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using h
  have jobs := sum_affine (fun i => (wireRow (x.rows i)).cost)
    (fun i => entries (x.rows i).menus) (70*z) 0 (x.row_affine)
  rw [Nat.zero_mul,Nat.add_zero,Nat.mul_assoc 70] at jobs
  have h : x.units+1 ≤ z := Nat.le_mul_of_pos_left _ (Nat.succ_pos d)
  simp only [write,batch_cost]
  rw [GameBounds.count_eq]
  change _ ≤ 128*z*(sum (fun i => entries (x.rows i).menus)+1)
  rw [Nat.mul_succ (128*z),Nat.mul_assoc 128]
  omega

end ATL.Encoding.Guarded.Input
