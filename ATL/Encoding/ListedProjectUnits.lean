import ATL.Encoding.ListedProjectMachine
import ATL.Encoding.ListedSetSize

namespace ATL.Encoding.Listed.Wire.Pull.Project.Model
open Forward Stack
variable {k p q : Nat}

theorem table_le (r : Row k p q) :
    (Batch.table r).length ≤ entries r.menus * (Batch.menus r).length := by
  have aux (js : List r.Profile) :
      (Resolve.input r js).length ≤ js.length * (Batch.menus r).length := by
    induction js with
    | nil => exact Nat.zero_le _
    | cons j js ih =>
      rw [show Resolve.input r (j::js) = selected r j (List.finRange k) ++ Resolve.input r js
        from rfl,List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm]
      exact Nat.add_le_add ih (Resolve.selected_le r j _)
  have := aux (fullProfiles r.menus)
  rw [fullProfiles_length] at this
  exact this

theorem bits (x : Source) :
    (source x).length = Sets.modelBits x + Sets.labels x + indexWidth x.states.val := by
  have h := Sets.split_length x
  rw [encode,List.length_append,putTree_length] at h
  unfold Sets.query at h
  unfold source
  simp only [List.length_nil] at h
  omega

theorem width_le (q : Nat) (hq : 0 < q) :
    indexWidth q ≤ q ∧ 2^indexWidth q ≤ 2*q := by
  constructor
  · exact (indexWidth_le_iff ..).mpr ⟨hq,Nat.le_of_lt Nat.lt_two_pow_self⟩
  · unfold indexWidth
    rw [Nat.pow_succ]
    by_cases h : q = 1
    · subst q; decide
    have := Nat.log2_self_le (Nat.ne_of_gt (show 0 < q-1 by omega))
    omega

theorem local_size (x : Source) (s : Fin x.states.val) :
    (Batch.menus (x.rows s)).length ≤ (source x).length := by
  rw [bits,Pipe.scale]
  have h := x.local_choices s
  have g := Nat.mul_le_mul_right (1+indexWidth x.states.val) (x.local_weight s)
  unfold Sets.modelBits
  omega

def units (x : Source) := x.states.val + x.memberships + x.atoms.val

theorem scales (x : Source) (ok : x.Valid) :
    let B := units x
    x.players.val ≤ B ∧ x.atoms.val ≤ B ∧ x.states.val ≤ B ∧
    (source x).length ≤ (B+1)*(B+8) := by
  intro B
  have k := x.players_le ok
  have w := (width_le _ x.states.property).1
  have a := Sets.estimate x ok
  have g : x.states.val ≤ B := by unfold B units; omega
  have t := Nat.mul_le_mul_left x.memberships (show 5+indexWidth x.states.val ≤ 5+B by omega)
  have l := Nat.mul_le_mul_right x.atoms.val g
  have z := Nat.mul_le_mul_right B (show x.memberships + x.atoms.val ≤ B by unfold B units; omega)
  rw [Nat.add_mul,Nat.mul_comm x.atoms.val B] at z
  rw [Nat.mul_add x.memberships 5 B] at t
  rw [bits,Nat.succ_mul B,Nat.mul_add B B 8]
  unfold Sets.labels B units at *
  omega

end ATL.Encoding.Listed.Wire.Pull.Project.Model
