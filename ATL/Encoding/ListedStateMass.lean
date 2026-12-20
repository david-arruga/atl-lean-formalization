import ATL.Encoding.ListedStateRows
import ATL.Encoding.ListedRadixCharge

namespace ATL.Encoding.Listed.Wire.Pull.StateWork
open Schedule
variable {k p q : Nat}

theorem profiles (r : Row k p q) (tag : Fin k → Log) (js : List r.Profile) :
    work (model r tag) (js.map Path.encodeJoint) ≤
      js.length * (q * r.weight * (3*indexWidth q)) := by
  induction js with
  | nil => simp [work]
  | cons j js ih =>
    rw [List.map_cons,work,Path.select_eq,Schedule.select_eq,List.length_cons,Nat.succ_mul,
      Nat.add_comm (js.length * _)]
    apply Nat.add_le_add _ ih
    exact Nat.le_trans (StateDigits.intersection_bound _)
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left q (r.selected_mass j)))

theorem weighted_row (r : Row k p q) (tag : Fin k → Log) :
    row (model r tag) ≤ entries r.menus * (q * r.weight * (3*indexWidth q)) := by
  have he := Path.count r.menus
  rw [(Path.build_eq _).1,List.length_map] at he
  rw [row,(Radix.ready _).1,Radix.measured_sizes,(Path.build_eq _).1,← he]
  exact profiles r tag _

theorem weighted_source (x : Source) (tags : Fin x.states.val → Fin x.players.val → Log)
    (N : Nat) (h : ∀ s, entries (x.rows s).menus ≤ N) :
    source x tags ≤ N * (x.states.val * x.memberships * (3*indexWidth x.states.val)) := by
  unfold source Source.memberships Source.total
  generalize List.finRange x.states.val = ss
  induction ss with
  | nil => simp
  | cons s ss ih =>
    simp only [List.map_cons,List.sum_cons,Nat.mul_add,Nat.add_mul]
    exact Nat.add_le_add (Nat.le_trans (weighted_row _ _) (Nat.mul_le_mul_right _ (h s))) ih

theorem payload (x : Source) : x.memberships * indexWidth x.states.val ≤ (encode x).length := by
  rw [Wire.length,Nat.mul_add x.memberships]
  omega

def envelope (B N : Nat) := N * (B * B * 3)

theorem by_size (x : Source) (tags : Fin x.states.val → Fin x.players.val → Log)
    (N : Nat) (h : ∀ s, entries (x.rows s).menus ≤ N) :
    source x tags ≤ envelope (encode x).length N := by
  apply Nat.le_trans (weighted_source x tags N h)
  apply Nat.mul_le_mul_left
  rw [Nat.mul_comm 3,← Nat.mul_assoc,Nat.mul_assoc x.states.val]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (fits x).states (payload x))

theorem all_decoded (x : Source) (tags : Fin x.states.val → Fin x.players.val → Log) :
    source x tags ≤ envelope (encode x).length (2^((encode x).length/2)) :=
  by_size x tags _ (profile_cap (roundTrip x))

theorem valid (x : Source) (tags : Fin x.states.val → Fin x.players.val → Log) (ok : x.Valid) :
    source x tags ≤ envelope (encode x).length (2^((encode x).length/4)) := by
  apply by_size
  intro s
  exact Nat.le_trans (entries_bound _) (Nat.pow_le_pow_right (by decide)
    (Nat.le_trans (x.local_choices s) (menus_quarter x ok)))

end ATL.Encoding.Listed.Wire.Pull.StateWork
