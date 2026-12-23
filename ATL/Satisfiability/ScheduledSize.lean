import ATL.Satisfiability.EliminationTruth

/-! Size of the finite model produced by the scheduled type-elimination
construction. The count concerns carrier states, not the length of an explicit
transition-table encoding. -/
namespace ATL.TypeElimination.ScheduledModel

variable {n p : Nat}

/-- Number of pairs in the scheduled carrier: one clock copy for each
surviving row. -/
def stateCount (root : InputFormula n p) := (survivors root).length * period root

theorem stateCount_eq (root : InputFormula n p) :
    stateCount root =
      (survivors root).length * (max 1 (agenda root).length * max 1 (survivors root).length) := by
  rfl

/-- On an accepted input the fallback width disappears, including when the
eventuality agenda itself is empty. -/
theorem stateCount_of_survivor (root : InputFormula n p)
    (live : 0 < (survivors root).length) :
    stateCount root = max 1 (agenda root).length * (survivors root).length ^ 2 := by
  unfold stateCount period width
  rw [Nat.max_eq_right (Nat.succ_le_iff.mpr live)]
  simp [Nat.pow_two, Nat.mul_assoc, Nat.mul_comm]

theorem agenda_length_le_closure (root : InputFormula n p) :
    (agenda root).length ≤ (closure root).length := by
  exact List.length_filterMap_le _ _

theorem survivors_length_le (root : InputFormula n p) :
    (survivors root).length ≤ 2 ^ (4 * root.decode.nodeCount) :=
  Nat.le_trans (survivors_length_le_types root) (types_length_le root)

/-- An accepted formula has a nonempty scheduled carrier. -/
theorem survivors_pos_of_accepts (root : InputFormula n p) (accepts : rejects root = false) :
    0 < (survivors root).length := by
  have hit : ∃ row ∈ survivors root, root ∈ row := by
    simpa [rejects, List.any_eq_true] using accepts
  obtain ⟨row, mem, _⟩ := hit
  apply List.length_pos_iff.mpr
  intro empty
  rw [empty] at mem
  simp at mem

/-- With L the decoded syntax-tree size, the scheduled witness has at most
`4L · 2^(8L)` states. The assumption L ≥ 1 pays for the inert one-element
agenda used when no eventuality occurs. -/
theorem stateCount_bound (root : InputFormula n p) (positive : 1 ≤ root.decode.nodeCount)
    (accepts : rejects root = false) :
    stateCount root ≤
      4 * root.decode.nodeCount * 2 ^ (8 * root.decode.nodeCount) := by
  let L := root.decode.nodeCount
  let R := (survivors root).length
  let E := (agenda root).length
  have rpos : 0 < R := survivors_pos_of_accepts root accepts
  have rbound : R ≤ 2 ^ (4 * L) := survivors_length_le root
  have ebound : E ≤ 4 * L :=
    Nat.le_trans (agenda_length_le_closure root) (closure_size root).2
  have emax : max 1 E ≤ 4 * L := by omega
  rw [stateCount_of_survivor root rpos]
  have square : R ^ 2 ≤ 2 ^ (8 * L) := by
    have product := Nat.mul_le_mul rbound rbound
    simpa only [Nat.pow_two, ← Nat.pow_add,
      show 4 * L + 4 * L = 8 * L by omega] using product
  exact Nat.mul_le_mul emax square

/-- Acceptance is witnessed in the scheduled model by a state inside the same
explicit carrier bound. -/
theorem satisfying_witness_bound (root : InputFormula n p) (accepts : rejects root = false) :
    ∃ s : State root, (model root).Satisfies root.decode s ∧
      stateCount root ≤ 4 * root.decode.nodeCount * 2 ^ (8 * root.decode.nodeCount) := by
  have hit : ∃ row ∈ survivors root, root ∈ row := by
    simpa [rejects, List.any_eq_true] using accepts
  obtain ⟨s, truth⟩ := (survives_iff_satisfied root).mp hit
  have positive : 1 ≤ root.decode.nodeCount := by
    cases root.decode <;> simp [Formula.nodeCount]
  exact ⟨s, truth, stateCount_bound root positive accepts⟩

end ATL.TypeElimination.ScheduledModel
