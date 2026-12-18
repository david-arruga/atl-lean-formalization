import ATL.Satisfiability.Branching

/-! A matching table with two actions per player. Each state is the code
of a complete bit vector, and every state can serve as the evaluation point. -/
namespace ATL.Branching
open MoveTable
variable {k q : Nat}

def table (pos : 0 < k) : FiniteCGS k (2^k) k where
  players_pos := pos
  moveCount _ _ := 2
  moves_pos _ _ := by decide
  transition _ j := childIndex j
  label s a := profileOfIndex (by decide : 0 < 2) (n := k) s a = 1

theorem next_label (pos : 0 < k) (s : Fin (2^k)) (j : Fin k → Fin 2) (a : Fin k) :
    (table pos).label ((table pos).transition s j) a ↔ j a = 1 := by
  simp only [table, profile_index]

theorem all_attained (pos : 0 < k) (s t : Fin (2^k)) :
    (table pos).toModel.attained s t :=
  ⟨profileOfIndex (by decide : 0 < 2) (n := k) t, index_profile _ _⟩

theorem table_satisfies (pos : 0 < k) (s : Fin (2^k)) :
    (table pos).toModel.Satisfies (tree pos).decode s := by
  apply (tree_iff _ _ pos).mpr
  intro a
  constructor
  · exact ⟨fun _ _ => (1 : Fin 2), fun j agree => (next_label pos s j a).mpr (agree a rfl)⟩
  · refine ⟨fun _ _ => (0 : Fin 2), fun j agree hit => ?_⟩
    have h : (0 : Fin 2) = 1 := (agree a rfl).symm.trans ((next_label pos s j a).mp hit)
    contradiction

theorem satisfiable (pos : 0 < k) : FiniteSatisfiable (tree pos).decode :=
  ⟨2^k, table pos, ⟨0, Nat.pow_pos (by decide)⟩, table_satisfies pos _⟩

theorem state_bound (pos : 0 < k) (G : FiniteCGS k q k) (s : Fin q)
    (sat : G.toModel.Satisfies (tree pos).decode s) : 2^k ≤ q := by
  simpa only [List.length_finRange] using
    branching_bound G.toModel s pos sat (List.finRange q) (fun t _ => List.mem_finRange t)

/-- The minimum is attained without adding a separate root. -/
theorem sharp (pos : 0 < k) :
    (∀ (r : Nat) (G : FiniteCGS k r k) (s : Fin r),
      G.toModel.Satisfies (tree pos).decode s → 2^k ≤ r) ∧
    (∃ G : FiniteCGS k (2^k) k, ∀ s,
      G.toModel.Satisfies (tree pos).decode s ∧ ∀ t, G.toModel.attained s t) :=
  ⟨fun _ => state_bound pos, table pos, fun s => ⟨table_satisfies pos s, all_attained pos s⟩⟩

end ATL.Branching
