import ATL.Encoding.ListedProjectUnits

namespace ATL.Encoding.Listed.Wire.Pull.Project.Model
open Forward Stack
variable {k p q : Nat}

theorem scale (E R : Nat) (he : 0 < E) (hr : 0 < R) :
    R ≤ E*R ∧ E ≤ E*R ∧ E*R ≤ E*R*R ∧ R*R ≤ E*R*R :=
  ⟨Nat.le_mul_of_pos_left _ he,Nat.le_mul_of_pos_right _ hr,
    Nat.le_mul_of_pos_right _ hr,Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ he)⟩

theorem pipe_le (r : Row k p q) (E R : Nat) (h : entries r.menus ≤ E)
    (a : k+1 ≤ R) (b : (Batch.menus r).length ≤ R) :
    pipeTime r ≤ 87*(E*R*R) := by
  let D := (Batch.menus r).length
  obtain ⟨s,t,u,_⟩ := scale E R (Nat.lt_of_lt_of_le (entries_pos _) h) (by omega)
  have f := Nat.le_trans (Pipe.bound r) (Pipe.monotone k D _ E h)
  have x := Nat.mul_le_mul (Nat.mul_le_mul_left E b) (show k ≤ R by omega)
  rw [Nat.mul_comm _ k] at x
  have y := Nat.mul_le_mul_right E a
  rw [Nat.mul_comm R E] at y
  have z := Nat.mul_le_mul_left E (show 17*D+5 ≤ 22*R by unfold D; omega)
  rw [Nat.mul_left_comm E 22] at z
  have g : pipeTime r ≤ Pipe.time r := by unfold pipeTime Pipe.time; omega
  unfold Pipe.budget D at *
  omega

theorem resolve_le (r : Row k p q) (E R : Nat) (h : entries r.menus ≤ E)
    (a : q ≤ R) (hq : 0 < q) (b : (Batch.menus r).length ≤ R) :
    Resolve.time r ≤ 26*(E*R*R) := by
  obtain ⟨i,j⟩ := width_le q hq
  obtain ⟨s,t,u,_⟩ := scale E R (Nat.lt_of_lt_of_le (entries_pos _) h) (by omega)
  have x := Nat.mul_le_mul (Nat.le_trans j (Nat.mul_le_mul_left 2 a))
    (show 5*(Batch.menus r).length+2*indexWidth q+5 ≤ 12*R by omega)
  rw [Nat.mul_mul_mul_comm 2 R 12 R] at x
  have y := Nat.mul_le_mul h (Nat.add_le_add_right x 1)
  rw [Nat.mul_add E,Nat.mul_left_comm E (2*12),← Nat.mul_assoc E R R,Nat.mul_one] at y
  have f := Resolve.bound r
  unfold Resolve.budget at f
  omega

theorem row_le (r : Row k p q) (E R : Nat) (h : entries r.menus ≤ E)
    (a : k+1 ≤ R) (hp : p ≤ R) (hc : q ≤ R) (hq : 0 < q)
    (b : (Batch.menus r).length ≤ R) :
    rowTime r ≤ 160*(E*R*R) := by
  obtain ⟨s,t,u,_⟩ := scale E R (Nat.lt_of_lt_of_le (entries_pos _) h) (by omega)
  have f := pipe_le r E R h a b
  have g := resolve_le r E R h hc hq b
  have v := Nat.le_trans (table_le r) (Nat.mul_le_mul h b)
  have m := Prep.subtotal r (List.finRange k)
  rw [Prep.exactInput] at m
  unfold rowTime cutTime denseTime transferTime Cut.time
  unfold Batch.menus at *
  dsimp only
  omega

end ATL.Encoding.Listed.Wire.Pull.Project.Model
