import ATL.Expressiveness.RecurrencePaths
import ATL.Model.FiniteCGS

/-! Indexed one-player tables. The same graph can label either the pulse
or the quiet state with the unique positive atom. -/
namespace ATL.Recurrence
open CTL
variable {n : Nat}
abbrev Index (n : Nat) := Fin (2*(n+1))

def number (s : State n) : Index n :=
  ⟨2*s.2.val + (if s.1 then 1 else 0), by split <;> omega⟩

def read (i : Index n) : State n :=
  (decide (i.val % 2 = 1), ⟨i.val / 2, by omega⟩)

@[simp] theorem read_number (s : State n) : read (number s) = s := by
  obtain ⟨b,i⟩ := s
  cases b <;> simp [read, number] <;> apply Fin.ext <;> dsimp <;> omega

@[simp] theorem number_read (i : Index n) : number (read i) = i := by
  apply Fin.ext
  simp only [number, read, decide_eq_true_eq]
  split <;> omega

instance (s t : State n) : Decidable (edge s t) := by
  unfold edge
  infer_instance

def mark (b : Bool) (s : State n) := if b then pulse s else ¬ pulse s

def table (n : Nat) (b : Bool) : FiniteCGS 1 (2*(n+1)) 1 where
  players_pos := by decide
  moveCount _ _ := 2*(n+1)
  moves_pos _ _ := by omega
  transition s j := if edge (read s) (read (j 0)) then j 0 else number (false, (read s).2)
  label s _ := mark b (read s)

variable (b : Bool)

theorem table_edge (s t : Index n) :
    (table n b).toModel.Edge s t ↔ edge (read s) (read t) := by
  constructor
  · rintro ⟨j, rfl⟩
    let v : Index n := j 0
    change edge (read s) (read (if edge (read s) (read v) then v else number (false, (read s).2)))
    split
    · assumption
    · rw [read_number]
      generalize read s = u
      obtain ⟨a,i⟩ := u
      cases a <;> simp [edge]
  · intro h
    exact ⟨fun _ => t, if_pos h⟩

theorem read_path {s : Index n} {v : Nat → Index n}
    (h : PathFrom (table n b).toModel.Edge s v) :
    PathFrom edge (read s) (fun i => read (v i)) :=
  ⟨congrArg read h.1, fun i => (table_edge b ..).mp (h.2 i)⟩

theorem number_path {s : Index n} {v : Nat → State n} (h : PathFrom edge (read s) v) :
    PathFrom (table n b).toModel.Edge s (fun i => number (v i)) := by
  refine ⟨(congrArg number h.1).trans (number_read s), fun i => (table_edge b ..).mpr ?_⟩
  simpa only [read_number] using h.2 i

theorem transport (q : Quantifier) (s : Index n)
    (P : (Nat → Index n) → Prop) (Q : (Nat → State n) → Prop)
    (eq : ∀ v, P v ↔ Q (fun i => read (v i))) :
    q.holds (table n b).toModel.Edge s P ↔ q.holds edge (read s) Q := by
  have inv (v : Nat → State n) : P (fun i => number (v i)) ↔ Q v := by
    simpa only [read_number] using eq (fun i => number (v i))
  cases q with
  | all =>
    exact ⟨fun h v path => (inv v).mp (h _ (number_path b path)),
      fun h v path => (eq v).mpr (h _ (read_path b path))⟩
  | somePath =>
    constructor
    · rintro ⟨v, path, win⟩
      exact ⟨_, read_path b path, (eq v).mp win⟩
    · rintro ⟨v, path, win⟩
      exact ⟨_, number_path b path, (inv v).mpr win⟩

private noncomputable def quant (C : Fin 1 → Prop) : Quantifier := by
  classical exact if C 0 then .somePath else .all

private theorem quant_eq (C : Fin 1 → Prop) : (quant C).coalition = C := by
  funext a
  have eq : a = 0 := Subsingleton.elim _ _
  subst a
  by_cases h : C 0 <;> simp [quant, h, Quantifier.coalition]

noncomputable def translate : ATL.Formula (Fin 1) (Fin 1) → CTL.Formula Unit
  | .atom _ => if b then .atom () else .neg (.atom ())
  | .neg f => .neg (translate f)
  | .disj f g => .disj (translate f) (translate g)
  | .next C f => .next (quant C) (translate f)
  | .always C f => .always (quant C) (translate f)
  | .until C f g => .until (quant C) (translate f) (translate g)

theorem table_truth (f : ATL.Formula (Fin 1) (Fin 1)) (s : Index n) :
    (table n b).toModel.Satisfies f s ↔ (translate b f).Satisfies edge label (read s) := by
  induction f generalizing s with
  | atom => cases b <;> rfl
  | neg f ih => exact not_congr (ih s)
  | disj f g ih jh => exact or_congr (ih s) (jh s)
  | next C f ih =>
    rw [Model.Satisfies, translate, CTL.Formula.Satisfies, ← quant_eq C,
      Model.enforces_iff_pathQuantifier, quant_eq]
    apply transport
    exact fun v => ih (v 1)
  | always C f ih =>
    rw [Model.Satisfies, translate, CTL.Formula.Satisfies, ← quant_eq C,
      Model.enforces_iff_pathQuantifier, quant_eq]
    apply transport
    exact fun v => forall_congr' fun i => ih (v i)
  | «until» C f g ih jh =>
    rw [Model.Satisfies, translate, CTL.Formula.Satisfies, ← quant_eq C,
      Model.enforces_iff_pathQuantifier, quant_eq]
    apply transport
    intro v
    exact exists_congr fun i => and_congr (jh (v i))
      (forall_congr' fun j => imp_congr Iff.rfl (ih (v j)))

end ATL.Recurrence
