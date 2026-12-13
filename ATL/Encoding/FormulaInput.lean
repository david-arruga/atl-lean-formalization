import ATL.Encoding.Formula

/-! Complete binary formula inputs. The syntax layer allows a zero-width
namespace, so the positive-player check belongs to each decision language. -/
namespace ATL.Encoding

structure FormulaInput where
  players : Nat
  atoms : Nat
  tree : InputFormula players atoms

/-- The grammar has no primitive constants. A successful parse with zero
atoms is impossible, even without an explicit parser guard. -/
theorem FormulaInput.atoms_pos (x : FormulaInput) : 0 < x.atoms :=
  Nat.zero_lt_of_lt x.tree.decode.baseAtom.isLt

def putFormula (x : FormulaInput) (rest : Word) : Word :=
  putHeader x.players (putHeader x.atoms (putTree x.tree rest))

def encodeFormula (x : FormulaInput) : Word := putFormula x []

theorem putFormula_eq (x : FormulaInput) (rest : Word) :
    putFormula x rest = encodeFormula x ++ rest := by
  unfold encodeFormula putFormula
  rw [← putHeader_append, ← putHeader_append, ← putTree_append, List.nil_append]

theorem encodeFormula_length (x : FormulaInput) :
    (encodeFormula x).length = x.players + 1 + (x.atoms + 1) +
      x.tree.payloadBits (indexWidth x.atoms) := by
  simp only [encodeFormula, putFormula, putHeader_length, putTree_length, List.length_nil]
  omega

/-- Parse the signature first, then interpret all indices and masks at that
signature. The returned tree carries both bounds in its type. -/
def readFormula (w : Word) : Option (FormulaInput × Word) := do
  let (k, xs) ← readHeader w
  let (p, ys) ← readHeader xs
  let (f, rest) ← readTree k p ys
  some (⟨k, p, f⟩, rest)

theorem readFormula_encode (x : FormulaInput) (rest : Word) :
    readFormula (encodeFormula x ++ rest) = some (x, rest) := by
  rw [← putFormula_eq]
  simp [putFormula, readFormula, readHeader_putHeader, readTree_putTree]

theorem readFormula_iff (w : Word) (x : FormulaInput) (rest : Word) :
    readFormula w = some (x, rest) ↔ w = encodeFormula x ++ rest := by
  refine ⟨?_, fun h => h.symm ▸ readFormula_encode x rest⟩
  simp only [readFormula, bind, Option.bind_eq_some_iff]
  rintro ⟨⟨k, xs⟩, hk, ⟨p, ys⟩, hp, ⟨f, zs⟩, hf, e⟩
  cases e
  dsimp only at hp hf ⊢
  rw [(readHeader_iff ..).mp hk, (readHeader_iff ..).mp hp, (readTree_iff ..).mp hf,
    ← putFormula_eq]
  rfl

/-- A standalone input must consume the entire word. -/
def decodeFormula (w : Word) : Option FormulaInput :=
  match readFormula w with
  | some (x, []) => some x
  | _ => none

theorem decodeFormula_iff (w : Word) (x : FormulaInput) :
    decodeFormula w = some x ↔ w = encodeFormula x := by
  constructor
  · intro h
    unfold decodeFormula at h
    split at h
    · rename_i y read
      cases h
      simpa using (readFormula_iff ..).mp read
    · contradiction
  · rintro rfl
    have read := readFormula_encode x []
    rw [List.append_nil] at read
    simp [decodeFormula, read]

@[simp] theorem decodeFormula_encode (x : FormulaInput) :
    decodeFormula (encodeFormula x) = some x :=
  (decodeFormula_iff ..).mpr rfl

/-- A failed parse is precisely the absence of a representation. -/
theorem decodeFormula_none_iff (w : Word) :
    decodeFormula w = none ↔ ¬ ∃ x, w = encodeFormula x := by
  constructor
  · rintro h ⟨x, rfl⟩
    simp at h
  · intro h
    cases e : decodeFormula w with
    | none => rfl
    | some x => exact (h ⟨x, (decodeFormula_iff ..).mp e⟩).elim

/-- Canonical formula words are prefix-free, even across different signatures. -/
theorem encodeFormula_prefix {x y : FormulaInput} {rest : Word}
    (h : encodeFormula x ++ rest = encodeFormula y) : x = y ∧ rest = [] := by
  have a := readFormula_encode x rest
  have b := readFormula_encode y []
  rw [h] at a
  rw [List.append_nil, a] at b
  exact Prod.mk.inj (Option.some.inj b)

theorem decodeFormula_trailing (x : FormulaInput) (b : Bool) (rest : Word) :
    decodeFormula (encodeFormula x ++ b :: rest) = none := by
  rw [decodeFormula_none_iff]
  rintro ⟨_, e⟩
  exact List.cons_ne_nil _ _ (encodeFormula_prefix e).2

end ATL.Encoding
