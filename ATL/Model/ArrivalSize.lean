import ATL.Model.Arrival

/-! Output memberships for the indexed ATS construction. One occurrence
records a player, that player's action, and a member of its proposed set.
This counts list entries before serialization. -/
namespace ATL.FiniteCGS
variable {k q p : Nat} (G : FiniteCGS k q p)

abbrev MembershipAt (s : Fin q) :=
  (a : Fin k) × Fin (G.moveCount s a) × G.toModel.Copy

def memberships (s : Fin q) : List (G.MembershipAt s) :=
  (G.jointProfiles s).flatMap fun (j : (a : Fin k) → Fin (G.moveCount s a)) =>
    (List.finRange k).map fun a => ⟨a, j a, Model.Copy.hit s j⟩

theorem mem_memberships (s : Fin q) (a : Fin k) (i : Fin (G.moveCount s a))
    (u : G.toModel.Copy) :
    (⟨a, i, u⟩ : G.MembershipAt s) ∈ G.memberships s ↔ G.toModel.cell s a i u := by
  constructor
  · intro h
    obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp h
    obtain ⟨b, _, hb⟩ := List.mem_map.mp hj
    cases hb
    exact ⟨j, rfl, rfl⟩
  · rintro ⟨j, rfl, rfl⟩
    exact List.mem_flatMap.mpr ⟨j, G.mem_jointProfiles s j,
      List.mem_map.mpr ⟨a, List.mem_finRange a, rfl⟩⟩

theorem length_memberships (s : Fin q) :
    (G.memberships s).length = k * actionProduct (G.moveCount s) := by
  rw [← G.length_jointProfiles]
  unfold memberships
  generalize G.jointProfiles s = js
  induction js with
  | nil => simp
  | cons j rest ih => simp [ih, Nat.mul_add, Nat.add_comm]

def membershipCount :=
  (G.copies.map fun u => (G.memberships (G.toModel.project u)).length).sum

private theorem local_le (s : Fin q) :
    actionProduct (G.moveCount s) ≤ G.transitionCount := by
  unfold transitionCount
  have h := List.mem_finRange s
  generalize List.finRange q = xs at *
  induction xs with
  | nil => cases h
  | cons a xs ih =>
    rw [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp h with rfl | tail
    · exact Nat.le_add_right _ _
    · exact Nat.le_trans (ih tail) (Nat.le_add_left _ _)

theorem membership_bound :
    G.membershipCount ≤ k * (G.transitionCount + G.transitionCount * G.transitionCount) := by
  let D := fun u => actionProduct (G.moveCount (G.toModel.project u))
  have start : ((List.finRange q).map fun s => k * D (.start s)).sum = k * G.transitionCount := by
    unfold transitionCount
    generalize List.finRange q = states
    induction states with
    | nil => simp
    | cons s rest ih =>
      rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ih, Nat.mul_add]
      rfl
  have hits (us : List G.toModel.Copy) :
      (us.map fun u => k * D u).sum ≤ k * (us.length * G.transitionCount) := by
    induction us with
    | nil => simp
    | cons u us ih =>
      rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul, Nat.mul_add, Nat.add_comm]
      exact Nat.add_le_add ih (Nat.mul_le_mul_left k (G.local_le _))
  have size := G.length_copies
  unfold copies at size
  rw [List.length_append, List.length_map, List.length_finRange] at size
  have size' := Nat.add_left_cancel size
  unfold membershipCount copies
  simp only [length_memberships, List.map_append, List.sum_append, List.map_map, Function.comp_def]
  rw [start, Nat.mul_add]
  apply Nat.add_le_add_left
  have hh := hits ((List.finRange q).flatMap fun s =>
    (G.jointProfiles s).map fun (j : (a : Fin k) → Fin (G.moveCount s a)) =>
      Model.Copy.hit (M := G.toModel) s j)
  rw [size'] at hh
  exact hh

/-- A cubic bound for the membership list under a budget charging players
and explicit profiles. This leaves encoding and construction time open. -/
theorem membership_cubic (N : Nat) (players : k ≤ N) (profiles : G.transitionCount ≤ N) :
    G.membershipCount ≤ 2 * N ^ 3 := by
  apply Nat.le_trans G.membership_bound
  have sq : G.transitionCount ≤ N * N := by
    cases N with
    | zero => exact profiles
    | succ n => exact Nat.le_trans profiles (by rw [Nat.mul_succ]; exact Nat.le_add_left _ _)
  have bound := Nat.mul_le_mul players (Nat.add_le_add sq (Nat.mul_le_mul profiles profiles))
  apply Nat.le_trans bound
  rw [Nat.mul_add, ← Nat.two_mul, Nat.pow_succ, Nat.pow_two, Nat.mul_comm N (N * N)]
  exact Nat.le_refl _

end ATL.FiniteCGS
