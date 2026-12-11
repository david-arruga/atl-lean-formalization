import ATL.Satisfiability.SuccessorType

/-! Voting profiles for signed next obligations, following Definitions 4.3–4.4
of Walther, Lutz, Wolter and Wooldridge. Each slot names a next formula and
its negation. The two summands represent the positive and negative votes. -/
namespace ATL.TypeElimination.Voting

variable {n m p : Nat}

abbrev Profile (n m : Nat) := Fin n → Sum (Fin m) (Fin m)

def lowMask (v : Profile n m) : Vector Bool n :=
  Vector.ofFn fun a => (v a).isLeft

def outsider (c : Vector Bool n) : Option (Fin n) :=
  (List.finRange n).find? fun a => !c[a.val]

private theorem outsider_low {c : Vector Bool n} {a : Fin n}
    (h : outsider c = some a) : c[a.val] = false := by
  simpa using List.find?_some h

private theorem outsider_exists {c : Vector Bool n} {a : Fin n}
    (h : c[a.val] = false) : ∃ b, outsider c = some b := by
  cases e : outsider c with
  | some b => exact ⟨b, rfl⟩
  | none =>
    have miss := List.find?_eq_none.mp e a (by simp)
    simp [h] at miss

/-- Select the negative slot requested by the designated outsider, provided
the coalition and the set of low voters agree with that slot. -/
def refutation (owner : Fin m → Vector Bool n) (v : Profile n m)
    (c : Vector Bool n) : Option (Fin m) := do
  if lowMask v != c then none else
    let a ← outsider c
    match v a with
    | .inl _ => none
    | .inr i => if owner i = c then some i else none

theorem mask_of_refutation {owner : Fin m → Vector Bool n} {v : Profile n m}
    {c : Vector Bool n} {i : Fin m} (h : refutation owner v c = some i) :
    lowMask v = c := by
  apply Classical.byContradiction
  intro hn
  simp [refutation, hn] at h

theorem unique_coalition {owner : Fin m → Vector Bool n} {v : Profile n m}
    {c d : Vector Bool n} {i j : Fin m}
    (hc : refutation owner v c = some i) (hd : refutation owner v d = some j) : c = d :=
  (mask_of_refutation hc).symm.trans (mask_of_refutation hd)

/-- Complete arbitrary low votes of members by assigning the requested
negative slot to every outsider. -/
def complete (c : Vector Bool n) (inside : Fin n → Fin m) (i : Fin m) : Profile n m :=
  fun a => if c[a.val] then .inl (inside a) else .inr i

theorem mask_complete (c : Vector Bool n) (inside : Fin n → Fin m) (i : Fin m) :
    lowMask (complete c inside i) = c := by
  ext j hj
  cases h : c[j] <;> simp [lowMask, complete, h]

theorem refutation_complete (owner : Fin m → Vector Bool n) (i : Fin m)
    (inside : Fin n → Fin m) {a : Fin n} (proper : (owner i)[a.val] = false) :
    refutation owner (complete (owner i) inside i) (owner i) = some i := by
  obtain ⟨b, hb⟩ := outsider_exists proper
  simp [refutation, mask_complete, hb, complete, outsider_low hb]

/-- Every profile matches a grand-coalition negative obligation. -/
def negativeMatch (owner : Fin m → Vector Bool n) (v : Profile n m) (i : Fin m) : Prop :=
  (∀ a : Fin n, (owner i)[a.val] = true) ∨ refutation owner v (owner i) = some i

/-- Single negation on raw syntax, so the obligation stays in the closure
even when the body already begins with a negation. -/
def opposite : InputFormula n p → InputFormula n p
  | .neg a => a
  | a => .neg a

theorem opposite_mem {root a : InputFormula n p} (ha : a ∈ closure root) :
    opposite a ∈ closure root := by
  apply closure_closed root a ha
  cases a <;> simp [opposite, obligations]

theorem opposite_label {root a : InputFormula n p} {child : InputFormula n p → Prop}
    (ht : IsType root child) (ha : a ∈ closure root) :
    child (opposite a) ↔ ¬ child a := by
  classical
  have negRule (x : InputFormula n p) (hx : InputFormula.neg x ∈ closure root) :
      child x ↔ ¬ child (.neg x) := ht.rules _ hx
  cases a with
  | neg x => exact negRule x ha
  | _ =>
    have h := negRule _ (by exact opposite_mem ha)
    change _ ↔ ¬ _
    exact ⟨fun hn hp => (h.mp hp) hn, fun hp => Classical.byContradiction fun hn => hp (h.mpr hn)⟩

/-- M1 and M2 for a proposed successor label at one voting profile. -/
structure Matching (owner : Fin m → Vector Bool n) (body : Fin m → InputFormula n p)
    (parent child : InputFormula n p → Prop) (v : Profile n m) : Prop where
  positive : ∀ i, parent (.next (owner i) (body i)) →
    (∀ a : Fin n, (owner i)[a.val] = true → v a = .inl i) → child (body i)
  negative : ∀ i, parent (.neg (.next (owner i) (body i))) →
    negativeMatch owner v i → child (opposite (body i))

theorem grand_negative {owner : Fin m → Vector Bool n} {body : Fin m → InputFormula n p}
    {parent child : InputFormula n p → Prop} {v : Profile n m}
    (h : Matching owner body parent child v) (i : Fin m)
    (grand : ∀ a : Fin n, (owner i)[a.val] = true)
    (hn : parent (.neg (.next (owner i) (body i)))) : child (opposite (body i)) :=
  h.negative i hn (Or.inl grand)

end ATL.TypeElimination.Voting
