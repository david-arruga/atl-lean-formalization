import ATL.Encoding.ListedProjectPrices

namespace ATL.Encoding.Listed.Wire.Pull.Project.Model
open Forward Stack
variable {k p q : Nat}

theorem overhead (x : Source) (R : Nat) (k : x.players.val ≤ R) (p : x.atoms.val ≤ R)
    (q : x.states.val ≤ R) :
    headerTime x.players.val x.atoms.val x.states.val + 1 ≤ 25*(R*R) := by
  have := Prime.width_le _ _ q
  have := (width_le _ x.states.property).1
  have hr := Nat.lt_of_lt_of_le x.states.property q
  have := Nat.le_mul_of_pos_right R hr
  unfold headerTime
  rw [Nat.pow_two] at *
  omega

def budget (R E : Nat) := 384 * (E*R*R*R)

theorem subtotal (x : Source) (R E : Nat) (k : x.players.val+1 ≤ R)
    (p : x.atoms.val ≤ R) (q : x.states.val ≤ R) (size : (source x).length ≤ R)
    (cap : ∀ i, entries (x.rows i).menus ≤ E) :
    (3*(source x).length+2)+2*time x ≤ budget R E := by
  have hr := Nat.lt_of_lt_of_le x.states.property q
  have he := Nat.lt_of_lt_of_le (entries_pos _) (cap x.start)
  obtain ⟨a,b,c,d⟩ := scale E R he hr
  have e := overhead x R (by omega) p q
  have t := x.total_le (fun i => rowTime (x.rows i)) (160*(E*R*R))
    (fun i => row_le _ E R (cap i) k p q x.states.property (Nat.le_trans (local_size x i) size))
  change elapsed x (List.finRange x.states.val) ≤ _ at t
  have g := Nat.le_trans t (Nat.mul_le_mul_right _ q)
  rw [Nat.mul_left_comm R 160,Nat.mul_comm R (E*R*R)] at g
  have := Nat.le_mul_of_pos_right (E*R*R) hr
  unfold time budget
  omega

theorem onBits (x : Source) (ok : x.Valid) :
    let N := (source x).length
    3*N+2+2*time x ≤ budget N (2^(N/4)) := by
  intro N
  have a : x.players.val+1 ≤ N ∧ x.atoms.val ≤ N ∧ x.states.val ≤ N := by
    unfold N
    rw [bits]
    unfold Sets.modelBits Sets.labels
    omega
  apply subtotal x N _ a.1 a.2.1 a.2.2 (Nat.le_refl _)
  intro i
  apply Nat.le_trans (entries_bound _)
  have f := local_size x i
  rw [Pipe.scale] at f
  have := (x.rows i).choices_le (ok i)
  have g := Nat.mul_le_mul_left (x.rows i).weight (indexWidth_pos x.states.val)
  rw [Nat.mul_one] at g
  rw [Nat.mul_add,Nat.mul_one] at f
  unfold N
  exact Nat.pow_le_pow_right (by decide) (by omega)

def radius (B : Nat) := (B+1)*(B+8)

theorem onLists (x : Source) (ok : x.Valid) :
    3*(source x).length+2+2*time x ≤ budget (radius (units x)) (2^x.memberships) := by
  obtain ⟨a,b,c,d⟩ := scales x ok
  have g : units x + 1 ≤ radius (units x) :=
    Nat.le_mul_of_pos_right _ (by omega)
  apply subtotal x (radius (units x)) (2^x.memberships) (by omega) (by omega) (by omega) d
  intro i
  exact Nat.le_trans ((x.rows i).profiles_le (ok i))
    (Nat.pow_le_pow_right (by decide) (x.local_weight i))

end ATL.Encoding.Listed.Wire.Pull.Project.Model
