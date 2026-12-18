import ATL.Expressiveness.RecurrenceTable

/-! LMO08 §4.2.2, using finite separating pairs for both quantifier
polarities. Both objectives use the unique positive atom of the table. -/
namespace ATL.Recurrence
open CTL
variable {q n : Nat}

def recurring (G : FiniteCGS 1 q 1) (s : Fin q) :=
  G.toModel.Enforces (fun _ => True) s (Often (fun t => G.label t 0))

def persistent (G : FiniteCGS 1 q 1) (s : Fin q) :=
  G.toModel.Enforces (fun _ => False) s (EventuallyAlways (fun t => G.label t 0))

theorem recurring_iff (s : Index n) :
    recurring (table n true) s ↔ EGF edge pulse (read s) := by
  unfold recurring
  refine ((table n true).toModel.enforces_iff_pathQuantifier .somePath s _).trans ?_
  exact transport true .somePath s (Often (fun t => (table n true).label t 0)) (Often pulse)
    (fun _ => Iff.rfl)

theorem persistent_iff (s : Index n) :
    persistent (table n false) s ↔ ¬ EGF edge pulse (read s) := by
  unfold persistent
  rw [← graph_dual]
  refine ((table n false).toModel.enforces_iff_pathQuantifier .all s _).trans ?_
  exact transport false .all s (EventuallyAlways (fun t => (table n false).label t 0))
    (EventuallyAlways (fun t => ¬ pulse t)) (fun _ => Iff.rfl)

noncomputable def threshold (b : Bool) (f : ATL.Formula (Fin 1) (Fin 1)) :=
  ((translate b f).toATL (Agent := Unit)).nodeCount

theorem threshold_bound (b : Bool) (f : ATL.Formula (Fin 1) (Fin 1)) :
    threshold b f ≤ 2 * f.nodeCount := by
  induction f with
  | atom => cases b <;> simp [threshold, translate, CTL.Formula.toATL, ATL.Formula.nodeCount]
  | neg _ ih | always _ _ ih | next _ _ ih =>
    unfold threshold at *
    simp only [translate, CTL.Formula.toATL, ATL.Formula.nodeCount]
    omega
  | disj _ _ ih jh | «until» _ _ _ ih jh =>
    unfold threshold at *
    simp only [translate, CTL.Formula.toATL, ATL.Formula.nodeCount]
    omega

theorem same_table (b : Bool) (f : ATL.Formula (Fin 1) (Fin 1)) :
    let m := 2 * f.nodeCount
    let G := table (m+1) b
    G.toModel.Satisfies f (number (lower m)) ↔ G.toModel.Satisfies f (number (upper m)) := by
  let m := 2 * f.nodeCount
  dsimp only
  rw [table_truth, table_truth, read_number, read_number,
    ← onePlayer_satisfies edge serial label (translate b f)]
  exact agreement (n := m+1) _ false (lower m).2 (top (m+1)) (threshold_bound b f)
    (Nat.le.step (threshold_bound b f))

theorem recurring_pair (f : ATL.Formula (Fin 1) (Fin 1)) :
    let m := 2 * f.nodeCount
    let G := table (m+1) true
    let s := number (lower m)
    let t := number (upper m)
    (G.toModel.Satisfies f s ↔ G.toModel.Satisfies f t) ∧ ¬ recurring G s ∧ recurring G t := by
  refine ⟨same_table true f, ?_⟩
  rw [recurring_iff, recurring_iff, read_number, read_number]
  exact ⟨below_stops (Nat.lt_succ_self _), top_often _⟩

theorem persistent_pair (f : ATL.Formula (Fin 1) (Fin 1)) :
    let m := 2 * f.nodeCount
    let G := table (m+1) false
    let s := number (lower m)
    let t := number (upper m)
    (G.toModel.Satisfies f s ↔ G.toModel.Satisfies f t) ∧ persistent G s ∧ ¬ persistent G t := by
  refine ⟨same_table false f, ?_⟩
  rw [persistent_iff, persistent_iff, read_number, read_number]
  exact ⟨below_stops (Nat.lt_succ_self _), fun no => no (top_often _)⟩

theorem recurring_not_definable :
    ¬ ∃ f : ATL.Formula (Fin 1) (Fin 1), ∀ (k : Nat) (G : FiniteCGS 1 k 1) (s : Fin k),
      G.toModel.Satisfies f s ↔ recurring G s := by
  rintro ⟨f, defines⟩
  obtain ⟨same, no, yes⟩ := recurring_pair f
  exact no ((defines _ _ _).mp (same.mpr ((defines _ _ _).mpr yes)))

theorem persistent_not_definable :
    ¬ ∃ f : ATL.Formula (Fin 1) (Fin 1), ∀ (k : Nat) (G : FiniteCGS 1 k 1) (s : Fin k),
      G.toModel.Satisfies f s ↔ persistent G s := by
  rintro ⟨f, defines⟩
  obtain ⟨same, yes, no⟩ := persistent_pair f
  exact no ((defines _ _ _).mp (same.mp ((defines _ _ _).mpr yes)))

end ATL.Recurrence
