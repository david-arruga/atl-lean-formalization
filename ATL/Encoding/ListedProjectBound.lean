import ATL.Encoding.ListedProjectHalt

namespace ATL.Encoding.Listed.Wire.Pull.Project.Pipe
open Forward Header
variable {k p q : Nat}

theorem scale (r : Row k p q) :
    (Batch.menus r).length = k + 2*Listed.choices r.menus + r.weight * (1+indexWidth q) := by
  have aux (as : List (Fin k)) :
      (directory r as).length = as.length + 2*(as.map fun i => (r.menus i).val).sum +
        (as.map fun i => mass (r.moves i)).sum * (1+indexWidth q) := by
    induction as with
    | nil => simp [directory]
    | cons i as ih =>
      rw [show directory r (i::as) = menuBits (r.moves i) ++ directory r as from rfl,
        List.length_append,ih]
      have h := menu_length (⟨r.moves i,r.positive i⟩ : Menu q)
      change (menuBits (r.moves i)).length = 1+2*(r.menus i).val +
        mass (r.moves i)*(1+indexWidth q) at h
      rw [h,List.length_cons,List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,Nat.add_mul]
      omega
  simpa only [Batch.menus,List.length_finRange,Listed.choices,Row.weight] using aux (List.finRange k)

def budget (k D E : Nat) :=
  2*(11*D+9+15*(2*(k*(E*D))+(k+1)*E)+E*(17*D+5))

theorem bound (r : Row k p q) :
    2*time r ≤ budget k (Batch.menus r).length (entries r.menus) := by
  let D := (Batch.menus r).length
  let E := entries r.menus
  have size := scale r
  have h : Listed.choices r.menus ≤ D := by unfold D; omega
  have a := Generate.written r.menus
  rw [Generate.words] at a
  have b := Nat.le_trans a (Nat.mul_le_mul_left k (Nat.le_trans
    (ActionBits.storage r.menus) (Nat.mul_le_mul_left E h)))
  have g := Layer.layers r.menus
  rw [Generate.records] at g
  have c := Cache.cells r.menus
  have f := Prep.subtotal r (List.finRange k)
  rw [Prep.exactInput] at f
  have p := Prep.bound r
  have t := Batch.sum_le r (fullProfiles r.menus) (List.finRange k)
  rw [fullProfiles_length] at t
  unfold time budget Layer.time Batch.duration
  unfold E D Batch.menus at *
  omega

theorem monotone (k D E F : Nat) (h : E ≤ F) :
    budget k D E ≤ budget k D F := by
  have := Nat.mul_le_mul_left k (Nat.mul_le_mul_right D h)
  have := Nat.mul_le_mul_left (k+1) h
  have := Nat.mul_le_mul_right (17*D+5) h
  unfold budget
  omega

theorem exponential (r : Row k p q) :
    2*time r ≤ budget k (Batch.menus r).length (2^((Batch.menus r).length/2)) := by
  apply Nat.le_trans (bound r)
  apply monotone
  apply Nat.le_trans (entries_bound _)
  have e := scale r
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem valid (r : Row k p q) (ok : r.Valid) :
    2*time r ≤ budget k (Batch.menus r).length (2^((Batch.menus r).length/4)) := by
  apply Nat.le_trans (bound r)
  apply monotone
  apply Nat.le_trans (entries_bound _)
  have e := scale r
  have := r.choices_le ok
  have := Nat.mul_le_mul_left r.weight (indexWidth_pos q)
  rw [Nat.mul_one] at this
  rw [Nat.mul_add,Nat.mul_one] at e
  exact Nat.pow_le_pow_right (by decide) (by omega)

end ATL.Encoding.Listed.Wire.Pull.Project.Pipe
