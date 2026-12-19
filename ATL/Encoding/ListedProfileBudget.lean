import ATL.Encoding.ListedProfileReceipt

namespace ATL.Encoding.Listed.Wire.Pull.Path
open Schedule


/-- Each new action visits one suffix and writes one action cell.
Each available alternative contributes one enumeration entry and a visit. -/
def Work.extra (a : Work) := 2*a.nodes + 2*a.options + a.projections

theorem node_bound (x : Source) (N : Nat)
    (h : ∀ i, entries (x.rows i).menus ≤ N) : nodes x ≤ (encode x).length*N := by
  apply Nat.le_trans (show nodes x ≤ x.profileCells by have := nodes_eq x; omega)
  apply Nat.le_trans (x.total_le (fun i => (x.rows i).build.2) ((x.players.val+1)*N) ?_)
  · rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (size_cap x)
  · intro i
    exact Nat.le_trans (x.rows i).build_bound (Nat.mul_le_mul_left _ (h i))

theorem cursor_bound (x : Source) (N : Nat)
    (h : ∀ i, entries (x.rows i).menus ≤ N) :
    projections .cursor x ≤ (encode x).length*N := by
  rw [projections_eq]
  have ht : profiles (prefixOf x) ≤ x.states.val*N :=
    x.total_le (fun i => entries (x.rows i).menus) N h
  apply Nat.le_trans (Nat.mul_le_mul_right _ ht)
  change x.states.val*N*x.players.val ≤ _
  rw [Nat.mul_right_comm]
  exact Nat.mul_le_mul_right _ (once_cap x)

theorem extra_source (m : Mode) (x : Source) (N : Nat)
    (h : ∀ i, entries (x.rows i).menus ≤ N) :
    (meter m (encode x)).extra ≤ 3*((encode x).length*N) + (encode x).length := by
  have := node_bound x N h
  have := cursor_bound x N h
  have := menus_half x
  simp only [meter_source,Work.extra]
  omega

def cap (B : Nat) := 3*(B*2^(B/2)) + B

theorem extra_bound (m : Mode) (w : Word) : (meter m w).extra ≤ cap w.length := by
  cases h : decode w with
  | none => rw [meter_bad m w h]; exact Nat.zero_le _
  | some x =>
    rw [(decode_iff ..).mp h]
    exact extra_source m x _ (profile_cap (roundTrip x))

theorem valid_extra (m : Mode) (x : Source) (ok : x.Valid) :
    (meter m (encode x)).extra ≤
      3*((encode x).length*2^((encode x).length/4)) + (encode x).length := by
  apply extra_source
  intro i
  exact Nat.le_trans (entries_bound _) (Nat.pow_le_pow_right (by decide)
    (Nat.le_trans (x.local_choices i) (menus_quarter x ok)))

def total (m : Mode) (w : Word) := Schedule.total m w + (meter m w).extra

theorem direct (w : Word) :
    total .direct w ≤ base w.length + directCap w.length * flatUnit w.length +
      5*w.length*(Directory.bits w.length+1) + cap w.length :=
  Nat.add_le_add (direct_budget _) (extra_bound ..)

theorem buffered (w : Word) :
    total .buffered w ≤ base w.length + w.length * flatUnit w.length +
      (7*w.length+directCap w.length)*(Directory.bits w.length+1) + cap w.length :=
  Nat.add_le_add (buffered_budget _) (extra_bound ..)

theorem unchanged (w : Word) :
    total .buffered w < total .direct w ↔ Schedule.total .buffered w < Schedule.total .direct w := by
  rw [total,total,mode_independent,Nat.add_lt_add_iff_right]

theorem malformed (m : Mode) (w : Word) (bad : decode w = none) :
    total m w = Directory.subtotal w := by
  rw [total,no_requests _ _ bad,meter_bad _ _ bad]
  rfl

end ATL.Encoding.Listed.Wire.Pull.Path
