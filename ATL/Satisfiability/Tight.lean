import ATL.Satisfiability.Agreement
import ATL.Satisfiability.General
import ATL.Satisfiability.CTLReduction

/-! Exact player support for typed ATL inputs. Positions in a mask name
players only when at least one occurrence sets that bit. -/
namespace ATL.InputFormula
variable {k p : Nat}

def mentions : InputFormula k p → Fin k → Bool
  | .atom _, _ => false
  | .neg f, a => f.mentions a
  | .disj f g, a => f.mentions a || g.mentions a
  | .next c f, a | .always c f, a => c[a.val] || f.mentions a
  | .until c f g, a => c[a.val] || f.mentions a || g.mentions a

theorem mentions_iff (f : InputFormula k p) (a : Fin k) :
    f.mentions a = true ↔ f.decode.support a := by
  induction f <;> simp [mentions, decode, Formula.support, members, *, or_assoc]

/-- Increasing order of the positions actually mentioned in the formula. -/
def namedPlayers (f : InputFormula k p) : List (Fin k) :=
  (List.finRange k).filter f.mentions

theorem mem_namedPlayers (f : InputFormula k p) (a : Fin k) :
    a ∈ f.namedPlayers ↔ f.decode.support a := by
  simp [namedPlayers, List.mem_finRange, mentions_iff]

theorem namedPlayers_nodup (f : InputFormula k p) : f.namedPlayers.Nodup :=
  List.Nodup.sublist List.filter_sublist (List.nodup_finRange k)

theorem namedPlayers_length_le (f : InputFormula k p) : f.namedPlayers.length ≤ k := by
  simpa only [namedPlayers, List.length_finRange] using List.length_filter_le f.mentions (List.finRange k)

private def selectMask (xs : List (Fin k)) (v : Vector Bool k) : Vector Bool xs.length :=
  Vector.ofFn fun j => v[(xs.get j).val]

/-- Use one list for the entire tree. Recomputing it separately for each
subformula could assign different indices to the same player. -/
def selectPlayers (xs : List (Fin k)) : InputFormula k p → InputFormula xs.length p
  | .atom a => .atom a
  | .neg f => .neg (selectPlayers xs f)
  | .disj f g => .disj (selectPlayers xs f) (selectPlayers xs g)
  | .next c f => .next (selectMask xs c) (selectPlayers xs f)
  | .always c f => .always (selectMask xs c) (selectPlayers xs f)
  | .until c f g => .until (selectMask xs c) (selectPlayers xs f) (selectPlayers xs g)

private theorem members_selectMask (xs : List (Fin k)) (i : Fin k → Fin xs.length)
    (right : ∀ j, i (xs.get j) = j) (c : Vector Bool k)
    (left : ∀ a, members c a → xs.get (i a) = a) :
    members (selectMask xs c) = Formula.imagePlayers i (members c) := by
  funext j
  have eq : members (selectMask xs c) j ↔ members c (xs.get j) := by
    simp [selectMask, members]
  apply propext
  rw [eq]
  constructor
  · intro h
    exact ⟨_, h, right j⟩
  · rintro ⟨a, ha, rfl⟩
    rwa [left a ha]

private theorem decode_selectPlayers (xs : List (Fin k)) (i : Fin k → Fin xs.length)
    (right : ∀ j, i (xs.get j) = j) (f : InputFormula k p)
    (left : ∀ a, f.decode.support a → xs.get (i a) = a) :
    (selectPlayers xs f).decode = f.decode.renamePlayers i := by
  induction f with
  | atom => rfl
  | neg f ih =>
    simp only [selectPlayers, decode, Formula.renamePlayers, ih left]
  | disj f g ih jh =>
    simp only [selectPlayers, decode, Formula.renamePlayers, ih (fun a ha => left a (.inl ha)),
      jh (fun a ha => left a (.inr ha))]
  | next c f ih | always c f ih =>
    simp only [selectPlayers, decode, Formula.renamePlayers,
      members_selectMask xs i right c (fun a ha => left a (.inl ha)),
      ih (fun a ha => left a (.inr ha))]
  | «until» c f g ih jh =>
    simp only [selectPlayers, decode, Formula.renamePlayers,
      members_selectMask xs i right c (fun a ha => left a (.inl ha)),
      ih (fun a ha => left a (.inr (.inl ha))), jh (fun a ha => left a (.inr (.inr ha)))]

def compact (f : InputFormula k p) : InputFormula f.namedPlayers.length p :=
  selectPlayers f.namedPlayers f

/-- On a nonempty support the compact masks realize an exact enumeration.
Unmentioned names can map to zero because they occur in no annotation. -/
theorem compact_exact (f : InputFormula k p) (pos : 0 < f.namedPlayers.length) :
    ∃ i : Fin k → Fin f.namedPlayers.length, f.decode.Faithful i ∧
      ¬ f.decode.HasOutsider i ∧ f.compact.decode = f.decode.renamePlayers i := by
  let xs := f.namedPlayers
  let i : Fin k → Fin xs.length := fun a =>
    if h : xs.idxOf a < xs.length then ⟨xs.idxOf a, h⟩ else ⟨0, pos⟩
  have left (a) (ha : f.decode.support a) : xs.get (i a) = a := by
    have mem : a ∈ xs := (f.mem_namedPlayers a).mpr ha
    have bound := List.idxOf_lt_length_of_mem mem
    simp only [i, dif_pos bound, List.get_eq_getElem]
    exact List.getElem_idxOf bound
  have right (j : Fin xs.length) : i (xs.get j) = j := by
    have eq : xs.idxOf (xs.get j) = j.val := f.namedPlayers_nodup.idxOf_getElem _ j.isLt
    apply Fin.ext
    have bound := List.idxOf_lt_length_of_mem (xs.get_mem j)
    simp only [i, dif_pos bound, eq]
  refine ⟨i, ?_, ?_, decode_selectPlayers xs i right f left⟩
  · intro a b ha hb e
    exact (left a ha).symm.trans ((congrArg xs.get e).trans (left b hb))
  · rintro ⟨j, unused⟩
    exact unused (xs.get j) ((f.mem_namedPlayers _).mp (xs.get_mem j)) (right j)

/-- Semantic reduction including empty support. No finite positive table
can interpret the compact tree when its player count is zero. -/
theorem compact_iff (f : InputFormula k p) :
    FiniteSatisfiable f.compact.decode ↔ f.decode.TightSatisfiable := by
  by_cases pos : 0 < f.namedPlayers.length
  · obtain ⟨i, hi, exactNames, eq⟩ := f.compact_exact pos
    rw [eq, Formula.tight_iff pos hi exactNames]
  · have empty (a) (ha : f.decode.support a) : False :=
      pos (List.length_pos_of_mem ((f.mem_namedPlayers a).mpr ha))
    exact iff_of_false (fun ⟨_, S, _⟩ => pos S.players_pos) (f.decode.empty_support empty).1

/-- Reject an empty support before running elimination. -/
def checkTight (f : InputFormula k p) : Bool :=
  let xs := f.namedPlayers
  if xs.isEmpty then false else !TypeElimination.rejects (selectPlayers xs f)

theorem checkTight_correct (f : InputFormula k p) :
    f.checkTight = true ↔ f.decode.TightSatisfiable := by
  rw [← compact_iff, TypeElimination.finiteSatisfiable_iff]
  change (if f.namedPlayers.isEmpty then false else !TypeElimination.rejects f.compact) = true ↔ _
  simp [List.isEmpty_iff, List.length_pos_iff]

/-- Compacting cannot increase the tree payload. -/
theorem compact_payload_le (f : InputFormula k p) (w : Nat) :
    f.compact.payloadBits w ≤ f.payloadBits w := by
  suffices ∀ g : InputFormula k p, (selectPlayers f.namedPlayers g).payloadBits w ≤
      g.payloadBits w from this f
  intro g
  have := f.namedPlayers_length_le
  induction g <;> simp only [payloadBits, selectPlayers] <;> omega

end ATL.InputFormula
