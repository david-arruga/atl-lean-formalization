import ATL.Satisfiability.WitnessStep

/-! A finite model candidate on surviving labels and a cyclic clock.
Each eventuality receives a block long enough for a full finite witness.
The local transition and clock lemmas do not assume the global truth lemma. -/
namespace ATL.TypeElimination.ScheduledModel
open Voting
variable {n p : Nat}

private def asEvent : InputFormula n p → Option (Eventuality n p)
  | .until c a b => some (.reach c a b)
  | .neg (.always c a) => some (.escape c a)
  | _ => none

def agenda (root : InputFormula n p) := (closure root).filterMap asEvent

theorem on_agenda (root : InputFormula n p) (e : Eventuality n p) (h : e.claim ∈ closure root) :
    e ∈ agenda root := by
  apply List.mem_filterMap.mpr
  exact ⟨e.claim, h, by cases e <;> rfl⟩

def width (root : InputFormula n p) := max 1 (survivors root).length
def period (root : InputFormula n p) := max 1 (agenda root).length * width root

private theorem width_pos (root : InputFormula n p) : 0 < width root := Nat.le_max_left ..
private theorem period_pos (root : InputFormula n p) : 0 < period root :=
  Nat.mul_pos (Nat.le_max_left ..) (width_pos root)

abbrev Clock (root : InputFormula n p) := Fin (period root)
abbrev State (root : InputFormula n p) := Fin (survivors root).length × Clock root

def advance (root : InputFormula n p) (t : Clock root) (d : Nat) : Clock root :=
  ⟨(t.val + d) % period root, Nat.mod_lt _ (period_pos root)⟩

theorem advance_add (root : InputFormula n p) (t : Clock root) (d k : Nat) :
    advance root (advance root t d) k = advance root t (d+k) := by
  apply Fin.ext
  simp [advance, Nat.mod_add_mod, Nat.add_assoc]

/-- An empty agenda uses an inert request for routing. At every represented
state the ordinary signed next clauses continue to hold. -/
def active (root : InputFormula n p) (t : Clock root) :=
  ((agenda root)[t.val / width root]?).getD (.reach (Vector.replicate n false) root root)

def remaining (root : InputFormula n p) (t : Clock root) := width root - 1 - t.val % width root

/-- From any clock value, a block for each closure eventuality starts
within one cycle, with the full witness height available. -/
theorem reaches_block (root : InputFormula n p) (t : Clock root) (e : Eventuality n p)
    (inside : e.claim ∈ closure root) :
    ∃ d ≤ period root, active root (advance root t d) = e ∧
      remaining root (advance root t d) + 1 = width root := by
  obtain ⟨k, hk, atK⟩ := List.getElem_of_mem (on_agenda root e inside)
  have w := width_pos root
  have limit : k * width root < period root :=
    Nat.mul_lt_mul_of_pos_right (Nat.lt_of_lt_of_le hk (Nat.le_max_right ..)) w
  let start := k * width root
  let d := if t.val ≤ start then start - t.val else period root - t.val + start
  have tt := t.isLt
  have atStart : (advance root t d).val = start := by
    change (t.val + d) % period root = start
    dsimp [d]
    split
    · rename_i le
      rw [Nat.add_sub_of_le le, Nat.mod_eq_of_lt limit]
    · have eq : t.val + (period root - t.val + start) = period root + start := by omega
      rw [eq, Nat.add_mod_left, Nat.mod_eq_of_lt limit]
  refine ⟨d, by dsimp [d, start]; split <;> omega, ?_, ?_⟩
  · have idx : (advance root t d).val / width root = k := by
      simp [atStart, start, Nat.mul_div_cancel _ w]
    simp [active, idx, hk, atK]
  · have off : (advance root t d).val % width root = 0 := by simp [atStart, start]
    simp only [remaining, off, Nat.sub_zero]
    omega

def model (root : InputFormula n p) : Model (Fin n) (State root) (Fin p) where
  Action _ _ := Fin ((slots root).length + (slots root).length + 1)
  actionNonempty _ _ := ⟨0⟩
  next s j := (Eventuality.witnessStep root (active root s.2) (survivors root)
    s.1 (remaining root s.2) j, advance root s.2 1)
  label s a := InputFormula.atom a ∈ (survivors root)[s.1.val]

theorem nextCompatible (root : InputFormula n p) (s : State root) :
    NextCompatible (model root).toGame s (· ∈ (survivors root)[s.1.val])
      (fun z a => a ∈ (survivors root)[z.1.val]) := by
  have localStep := (Eventuality.witnessStep_spec root (active root s.2) (survivors root)
    s.1 (remaining root s.2) (fun k => survivor_isType root (List.getElem_mem ..))
    (survivor_obligations root s.1).1).1
  exact ⟨fun c a h => localStep.positive c a h, fun c a h m => localStep.negative c a h m⟩

end ATL.TypeElimination.ScheduledModel
