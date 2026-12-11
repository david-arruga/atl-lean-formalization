import ATL.Satisfiability.Voting

/-! Formula-indexed votes and finite search for a matching successor type. -/
namespace ATL.TypeElimination.Voting

variable {n p : Nat}
abbrev Slot (n p : Nat) := Vector Bool n × InputFormula n p

private def nextSlot : InputFormula n p → Option (Slot n p)
  | .next c a => some (c, a)
  | _ => none

private def distinct [DecidableEq α] (xs : List α) := xs.eraseDups

/-- Positive and negative votes share the index of the underlying next formula. -/
def slots (root : InputFormula n p) : List (Slot n p) :=
  distinct ((closure root).filterMap nextSlot)

theorem mem_slots (root : InputFormula n p) (c : Vector Bool n) (a : InputFormula n p) :
    (c, a) ∈ slots root ↔ .next c a ∈ closure root := by
  simp only [slots, distinct, List.mem_eraseDups, List.mem_filterMap]
  constructor
  · rintro ⟨x, hx, e⟩
    cases x <;> simp [nextSlot] at e
    obtain ⟨rfl, rfl⟩ := e
    exact hx
  · intro hx
    exact ⟨.next c a, hx, rfl⟩

theorem mem_slots_negative (root : InputFormula n p) (c : Vector Bool n) (a : InputFormula n p) :
    (c, a) ∈ slots root ↔ .neg (.next c a) ∈ closure root := by
  rw [mem_slots]
  exact ⟨fun h => closure_closed root _ h _ (by simp [obligations]),
    fun h => closure_closed root _ h _ (by simp [obligations])⟩

theorem slots_size (root : InputFormula n p) :
    (slots root).Nodup ∧ (slots root).length ≤ 4 * root.decode.nodeCount := by
  obtain ⟨nd, len⟩ := eraseDups_spec ((closure root).filterMap nextSlot)
  exact ⟨nd, Nat.le_trans len (Nat.le_trans (List.length_filterMap_le ..) (closure_size root).2)⟩

abbrev RootProfile (root : InputFormula n p) := Profile n (slots root).length

def Matches (root : InputFormula n p) (parent child : List (InputFormula n p))
    (v : RootProfile root) : Prop :=
  Matching (fun i => ((slots root)[i.val]).1) (fun i => ((slots root)[i.val]).2)
    (· ∈ parent) (· ∈ child) v

instance negativeMatchDecidable {m : Nat} (owner : Fin m → Vector Bool n) (v : Profile n m) (i : Fin m) :
    Decidable (negativeMatch owner v i) := by unfold negativeMatch; infer_instance

instance matchesDecidable (root : InputFormula n p) (parent child : List (InputFormula n p))
    (v : RootProfile root) : Decidable (Matches root parent child v) := by
  unfold Matches
  apply decidable_of_iff _ (Iff.intro (fun h => Matching.mk h.1 h.2)
    (fun h => And.intro h.positive h.negative))

/-- Select the first matching row in the supplied candidate family. -/
def chooseSuccessor (root : InputFormula n p) (parent : List (InputFormula n p))
    (v : RootProfile root) (rows : List (List (InputFormula n p))) :=
  rows.find? fun child => decide (Matches root parent child v)

theorem chooseSuccessor_sound {root : InputFormula n p} {parent child : List (InputFormula n p)}
    {v : RootProfile root} {rows} (h : chooseSuccessor root parent v rows = some child) :
    child ∈ rows ∧ Matches root parent child v := by
  unfold chooseSuccessor at h
  have ok := List.find?_some h
  exact ⟨List.mem_of_find?_eq_some h, of_decide_eq_true ok⟩

theorem chooseSuccessor_none (root : InputFormula n p) (parent : List (InputFormula n p))
    (v : RootProfile root) (rows) :
    chooseSuccessor root parent v rows = none ↔ ∀ child ∈ rows, ¬ Matches root parent child v := by
  simp [chooseSuccessor, List.find?_eq_none]

/-- Search over all local types succeeds exactly when a matching local type exists. -/
theorem local_successor_iff (root : InputFormula n p) (parent : List (InputFormula n p))
    (v : RootProfile root) :
    (∃ child, chooseSuccessor root parent v (types root) = some child) ↔
      ∃ child, IsType root (· ∈ child) ∧ Matches root parent child v := by
  constructor
  · rintro ⟨child, h⟩
    obtain ⟨mem, hm⟩ := chooseSuccessor_sound h
    exact ⟨child, isType_of_mem mem, hm⟩
  · rintro ⟨child, ht, hm⟩
    obtain ⟨row, hr, same⟩ := (isType_iff_enumerated root (· ∈ child)).mp ht
    have eq : (· ∈ row) = (fun x => x ∈ child) := funext fun x => propext (same x)
    cases e : chooseSuccessor root parent v (types root) with
    | some row => exact ⟨row, rfl⟩
    | none =>
      apply False.elim
      apply (chooseSuccessor_none ..).mp e row hr
      unfold Matches at hm ⊢
      rw [eq]
      exact hm

/-- A grand-coalition positive vote skips a candidate missing its target.
With the negative parent label the same profile accepts that candidate
when its label contains the opposite. -/
example :
    let a : InputFormula 1 1 := .atom 0
    let x := InputFormula.next #v[true] a
    let v : RootProfile x := fun _ => .inl ⟨0, by decide⟩
    chooseSuccessor x [x] v [[.neg a], [a]] = some [a] ∧
      chooseSuccessor x [.neg x] v [[a]] = none ∧
      chooseSuccessor x [.neg x] v [[.neg a]] = some [.neg a] := by decide

end ATL.TypeElimination.Voting
