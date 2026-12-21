import ATL.Model.ArrivalSize

/-! LMO08 Definition 2.2 under the interpretation of one entry per full
profile. Separate the materialized output from a dictionary indexed by
source state. Neither count includes storage for labels or pointers. -/
namespace ATL.FiniteCGS
variable {k q p : Nat} (G : FiniteCGS k q p)

def sharedCount := ((List.finRange q).map fun s => (G.memberships s).length).sum

theorem shared_exact : G.sharedCount = k * G.transitionCount := by
  simp only [sharedCount, length_memberships, transitionCount]
  generalize List.finRange q = states
  induction states with
  | nil => simp
  | cons s rest ih => simp only [List.map_cons, List.sum_cons, ih, Nat.mul_add]

theorem fixed_players :
    G.membershipCount ≤ k * (q + G.transitionCount)^2 := by
  apply Nat.le_trans G.membership_bound
  apply Nat.mul_le_mul_left
  rw [Nat.pow_two]
  cases q with
  | zero => simp [transitionCount]
  | succ q =>
    rw [Nat.add_mul]
    apply Nat.add_le_add
    · rw [Nat.succ_mul]; omega
    · exact Nat.mul_le_mul_left _ (Nat.le_add_left _ _)

theorem charged_signature :
    G.membershipCount ≤ (k + q + G.transitionCount)^3 := by
  apply Nat.le_trans G.fixed_players
  rw [Nat.pow_succ _ 2, Nat.mul_comm _ (k + q + G.transitionCount)]
  exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) _)

/-- The upper estimate is attained whenever there is only one state. -/
theorem one_state (H : FiniteCGS k 1 p) :
    H.membershipCount = (1 + H.transitionCount) * (k * H.transitionCount) := by
  have e (u : H.toModel.Copy) :
      (H.memberships (H.toModel.project u)).length = k * H.transitionCount := by
    rw [length_memberships, Subsingleton.elim (H.toModel.project u) 0]
    simp [transitionCount, List.finRange_succ]
  simp only [membershipCount, e, List.map_const', List.sum_replicate_nat, length_copies]

namespace Stress

/-- Player zero has d+1 choices. Every other player has exactly one. -/
def loop (n d : Nat) : FiniteCGS (n+1) 1 1 where
  players_pos := Nat.succ_pos _
  moveCount _ a := if a.val = 0 then d+1 else 1
  moves_pos _ a := by split <;> omega
  transition _ _ := 0
  label _ _ := True

private theorem units (n : Nat) : actionProduct (fun _ : Fin n => 1) = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [actionProduct, ih, Nat.one_mul]

theorem entries (n d : Nat) : (loop n d).transitionCount = d+1 := by
  simp [transitionCount, List.finRange_succ, loop, actionProduct, units]

theorem counts (n d : Nat) :
    (loop n d).sharedCount = (n+1)*(d+1) ∧
    (loop n d).membershipCount = (1+(d+1))*((n+1)*(d+1)) := by
  rw [shared_exact, one_state, entries]
  exact ⟨rfl,rfl⟩

/-- No function of states plus profile entries controls even the signature. -/
theorem unbounded (f : Nat → Nat) :
    ∃ (k : Nat) (H : FiniteCGS k 1 1),
      H.transitionCount = 1 ∧ f (1+H.transitionCount) < k ∧
      H.sharedCount = k ∧ H.membershipCount = 2*k := by
  refine ⟨f 2 + 1, loop (f 2) 0, ?_⟩
  simp [entries, (counts _ _).1, (counts _ _).2]

/-- At fixed k=q=1 the hits alone exceed C q² m for some m.
This concerns full enumeration of this construction only. -/
theorem hits_exceed (C : Nat) :
    let H := loop 0 C
    C * 1^2 * H.transitionCount < H.membershipCount - H.sharedCount := by
  dsimp only
  rw [entries, (counts _ _).1, (counts _ _).2, Nat.add_mul 1, Nat.one_mul,
    Nat.one_mul, Nat.one_pow, Nat.mul_one, Nat.succ_mul C]
  omega

end Stress
end ATL.FiniteCGS
