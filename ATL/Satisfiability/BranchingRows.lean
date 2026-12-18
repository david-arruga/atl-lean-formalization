import ATL.Satisfiability.BranchingWitness
import ATL.Model.FiniteMoveArena

/-! A consequence for explicit tables. Every state contributes at least
one joint profile. Only the evaluation state needs the full binary menu. -/
namespace ATL.Branching
open FiniteCGS MoveTable
variable {k q : Nat}

theorem root_profiles (pos : 0 < k) (G : FiniteCGS k q k) (s : Fin q)
    (sat : G.toModel.Satisfies (tree pos).decode s) :
    2^k ≤ actionProduct (G.moveCount s) := by
  let xs := (G.jointProfiles s).map (G.transition s)
  have cover : ∀ t, G.toModel.attained s t → t ∈ xs := by
    rintro _ ⟨j, rfl⟩
    exact List.mem_map.mpr ⟨j, G.mem_jointProfiles s j, rfl⟩
  simpa only [xs, List.length_map, length_jointProfiles] using
    branching_bound G.toModel s pos sat xs cover

private theorem split_count (G : FiniteCGS k q k) (s : Fin q) :
    G.transitionCount = actionProduct (G.moveCount s) +
      (((List.finRange q).erase s).map fun t => actionProduct (G.moveCount t)).sum := by
  unfold transitionCount
  rw [((List.perm_cons_erase (List.mem_finRange s)).map
    (fun t => actionProduct (G.moveCount t))).sum_nat]
  rfl

theorem transition_bound (pos : 0 < k) (G : FiniteCGS k q k) (s : Fin q)
    (sat : G.toModel.Satisfies (tree pos).decode s) :
    2^k + (2^k - 1) ≤ G.transitionCount := by
  have rest (xs : List (Fin q)) :
      xs.length ≤ (xs.map fun t => actionProduct (G.moveCount t)).sum := by
    induction xs with
    | nil => exact Nat.le_refl _
    | cons t xs ih =>
      have mem := G.mem_jointProfiles t (fun a => ⟨0, G.moves_pos t a⟩)
      have positive := List.length_pos_of_mem mem
      rw [length_jointProfiles] at positive
      rw [List.length_cons, List.map_cons, List.sum_cons]
      omega
  rw [split_count G s]
  apply Nat.add_le_add (root_profiles pos G s sat)
  apply Nat.le_trans _ (rest _)
  rw [List.length_erase_of_mem (List.mem_finRange s), List.length_finRange]
  exact Nat.sub_le_sub_right (state_bound pos G s sat) 1

def root (k : Nat) : Fin (2^k) := ⟨0, Nat.pow_pos (by decide)⟩

def sparse (pos : 0 < k) : FiniteCGS k (2^k) k where
  players_pos := pos
  label := (table pos).label
  moveCount s _ := if s = root k then 2 else 1
  moves_pos s _ := by split <;> decide
  transition s j := if h : s = root k then
      childIndex (k := 2) (fun a : Fin k => ⟨(j a).val, by
        have := (j a).isLt
        simp only [if_pos h] at this
        exact this⟩)
    else s

theorem sparse_satisfies (pos : 0 < k) :
    (sparse pos).toModel.Satisfies (tree pos).decode (root k) := by
  have label (j : Fin k → Fin 2) (a : Fin k) :
      (sparse pos).label ((sparse pos).transition (root k) j) a ↔ j a = 1 := by
    change (table pos).label _ a ↔ _
    simp [sparse, table, profile_index]
  apply (tree_iff _ _ pos).mpr
  intro a
  constructor
  · exact ⟨fun _ _ => (1 : Fin 2), fun j agree => (label j a).mpr (agree a rfl)⟩
  · refine ⟨fun _ _ => (0 : Fin 2), fun j agree hit => ?_⟩
    have h : (0 : Fin 2) = 1 := (agree a rfl).symm.trans ((label j a).mp hit)
    contradiction

private theorem uniform_product (n d : Nat) :
    actionProduct (fun _ : Fin n => d) = d^n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [actionProduct, ih, Nat.pow_succ, Nat.mul_comm]

theorem sparse_count (pos : 0 < k) :
    (sparse pos).transitionCount = 2^k + (2^k - 1) := by
  rw [split_count _ (root k)]
  have first : actionProduct ((sparse pos).moveCount (root k)) = 2^k := by
    simp [sparse, uniform_product]
  rw [first]
  have rest (xs : List (Fin (2^k))) (absent : root k ∉ xs) :
      (xs.map fun t => actionProduct ((sparse pos).moveCount t)).sum = xs.length := by
    induction xs with
    | nil => rfl
    | cons t xs ih =>
      have ne : t ≠ root k := fun eq => absent (List.mem_cons.mpr (.inl eq.symm))
      have tail := ih (fun mem => absent (List.mem_cons.mpr (.inr mem)))
      rw [List.map_cons, List.sum_cons, tail]
      simp [sparse, ne, uniform_product, Nat.add_comm]
  rw [rest _ (List.nodup_finRange _).not_mem_erase,
    List.length_erase_of_mem (List.mem_finRange _), List.length_finRange]

end ATL.Branching
