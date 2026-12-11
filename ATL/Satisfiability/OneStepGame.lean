import ATL.Satisfiability.MatchingSearch
import ATL.Completeness.MoveTable

/-! A finite legal CGS arena for type elimination. Raw actions are digits.
The collective residue lets an outsider answer *any* actions already fixed
by a proper coalition. The resulting signed votes index the matching search. -/
namespace ATL.TypeElimination.Voting

variable {n m p : Nat}

abbrev Digits (n m : Nat) := Fin n → Fin (m + m + 1)

private def residue (hm : 0 < m) (j : Digits n m) : Fin m :=
  ⟨MoveTable.vote m m j % m, Nat.mod_lt _ hm⟩

private def lowIndex (hm : 0 < m) (j : Digits n m) (a : Fin n) : Fin m :=
  ⟨(j a).val % m, Nat.mod_lt _ hm⟩

def signedVotes (owner : Fin m → Vector Bool n) (hm : 0 < m) (j : Digits n m) : Profile n m :=
  fun a => if (j a).val < m ∨ (owner (residue hm j))[a.val] = true then
    .inl (lowIndex hm j a) else .inr (residue hm j)

private theorem positive_digit (owner : Fin m → Vector Bool n) (hm : 0 < m)
    (j : Digits n m) (a : Fin n) (i : Fin m) (h : (j a).val = i.val) :
    signedVotes owner hm j a = .inl i := by
  have lt : (j a).val < m := h ▸ i.isLt
  have eq : lowIndex hm j a = i := Fin.ext (by simp [lowIndex, h, Nat.mod_eq_of_lt i.isLt])
  simp [signedVotes, lt, eq]

theorem blocking_reply (owner : Fin m → Vector Bool n) (hm : 0 < m) (i : Fin m)
    (move : (a : Fin n) → InputFormula.members (owner i) a → Fin (m + m + 1)) :
    ∃ j : Digits n m, (∀ a ha, j a = move a ha) ∧ negativeMatch owner (signedVotes owner hm j) i := by
  classical
  by_cases allIn : ∀ a : Fin n, (owner i)[a.val] = true
  · exact ⟨fun a => move a (allIn a), fun _ _ => rfl, Or.inl allIn⟩
  obtain ⟨a, ha⟩ := Classical.not_forall.mp allIn
  obtain ⟨j, compat, outside, hit⟩ := MoveTable.reply (m := m) (l := m) (by omega)
    (InputFormula.members (owner i)) ⟨a, ha⟩ i move
  have selected : residue hm j = i := Fin.ext hit
  have eq : signedVotes owner hm j = complete (owner i) (lowIndex hm j) i := by
    funext b
    cases hb : (owner i)[b.val] with
    | true => simp [signedVotes, complete, selected, hb]
    | false =>
      have high := (outside b (by simpa [InputFormula.members, hb])).1
      simp [signedVotes, complete, selected, hb, Nat.not_lt_of_ge high]
  exact ⟨j, compat, Or.inr (eq ▸ refutation_complete owner i _ (by simpa using ha))⟩

abbrev RootDigits (root : InputFormula n p) := Digits n (slots root).length

def arena (root : InputFormula n p) :=
  MoveTable.game n ((slots root).length + (slots root).length + 1) (by omega)

private def ownerOf (root : InputFormula n p) (i : Fin (slots root).length) :=
  ((slots root)[i.val]).1

/-- With no next slots each player has one digit, and any candidate child
meets the empty family of next obligations. -/
def selectChild (root : InputFormula n p) (parent : List (InputFormula n p))
    (rows : List (List (InputFormula n p))) (j : RootDigits root) :=
  if hm : 0 < (slots root).length then
    chooseSuccessor root parent (signedVotes (ownerOf root) hm j) rows
  else rows.head?

theorem selectChild_mem {root : InputFormula n p} {parent child rows} {j : RootDigits root}
    (h : selectChild root parent rows j = some child) : child ∈ rows := by
  unfold selectChild at h
  split at h
  · exact (chooseSuccessor_sound h).1
  · cases rows <;> simp_all

private theorem slotIndex {root : InputFormula n p} {c : Vector Bool n} {a : InputFormula n p}
    (h : (c, a) ∈ slots root) :
    ∃ i : Fin (slots root).length, (slots root)[i.val] = (c, a) := by
  obtain ⟨i, hi, e⟩ := List.getElem_of_mem h
  exact ⟨⟨i, hi⟩, e⟩

/-- If every legal profile selects a child from local types, the legal moves
at the root realize every signed next obligation of the parent type. -/
theorem selected_nextCompatible (root : InputFormula n p) (parent : List (InputFormula n p))
    (rows : List (List (InputFormula n p))) (child : RootDigits root → List (InputFormula n p))
    (parentType : IsType root (· ∈ parent))
    (typed : ∀ row ∈ rows, IsType root (· ∈ row))
    (selected : ∀ j, selectChild root parent rows j = some (child j)) :
    NextCompatible (arena root) none (· ∈ parent)
      (fun s a => a ∈ s.elim parent child) := by
  let m := (slots root).length
  have matching (hm : 0 < m) (j : RootDigits root) :
      Matches root parent (child j) (signedVotes (ownerOf root) hm j) :=
    (chooseSuccessor_sound (by simpa [selectChild, hm, m] using selected j :
      chooseSuccessor root parent (signedVotes (ownerOf root) hm j) rows = some (child j))).2
  constructor
  · intro c a pos
    obtain ⟨i, hi⟩ := slotIndex ((mem_slots root c a).mpr (parentType.subset _ pos))
    have hm : 0 < m := Nat.zero_lt_of_lt i.isLt
    refine ⟨fun _ _ => ⟨i.val, by have := i.isLt; change _ < m + m + 1; omega⟩, ?_⟩
    intro j compat
    have voted (b : Fin n) (hb : ((slots root)[i.val]).1[b.val] = true) :
        signedVotes (ownerOf root) hm j b = .inl i := by
      exact positive_digit _ hm j b i (congrArg Fin.val (compat b (by simpa [hi, InputFormula.members] using hb)))
    have h := (matching hm j).positive i (by simpa [hi] using pos) voted
    simpa [hi, arena, MoveTable.game] using h
  · intro c a neg move
    obtain ⟨i, hi⟩ := slotIndex ((mem_slots_negative root c a).mpr (parentType.subset _ neg))
    have hm : 0 < m := Nat.zero_lt_of_lt i.isLt
    have owner : ownerOf root i = c := congrArg Prod.fst hi
    obtain ⟨j, compat, block⟩ := blocking_reply (ownerOf root) hm i
      (fun b hb => move b (owner ▸ hb))
    refine ⟨j, fun b hb => compat b (owner.symm ▸ hb), ?_⟩
    have target := (matching hm j).negative i (by simpa [hi] using neg) block
    have hc := typed (child j) (selectChild_mem (selected j))
    have inside : .next c a ∈ closure root := (mem_slots root c a).mp ((mem_slots_negative root c a).mpr (parentType.subset _ neg))
    have body := closure_closed root _ inside a (by simp [obligations])
    exact (opposite_label hc body).mp (by simpa [hi] using target)

end ATL.TypeElimination.Voting
