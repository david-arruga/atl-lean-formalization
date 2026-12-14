/-! Canonical fields for the binary ATL input languages. All readers return
the unused suffix. The definitions and proofs are independent of game semantics. -/
namespace ATL.Encoding

abbrev Word := List Bool

/-- Prefix n ones and a terminating zero. -/
def putHeader : Nat → Word → Word
  | 0, w => false :: w
  | n+1, w => true :: putHeader n w

def readHeader : Word → Option (Nat × Word)
  | [] => none
  | false :: w => some (0, w)
  | true :: w => (readHeader w).map fun (n, rest) => (n+1, rest)

theorem putHeader_append (n : Nat) (x y : Word) :
    putHeader n (x ++ y) = putHeader n x ++ y := by
  induction n <;> simp [putHeader, *]

theorem putHeader_length (n : Nat) (w : Word) :
    (putHeader n w).length = n + 1 + w.length := by
  induction n <;> simp [putHeader, *] <;> omega

theorem readHeader_putHeader (n : Nat) (w : Word) :
    readHeader (putHeader n w) = some (n, w) := by
  induction n <;> simp [putHeader, readHeader, *]

theorem readHeader_iff (w : Word) (n : Nat) (rest : Word) :
    readHeader w = some (n, rest) ↔ w = putHeader n rest := by
  refine ⟨?_, fun h => h.symm ▸ readHeader_putHeader n rest⟩
  induction w generalizing n with
  | nil => simp [readHeader]
  | cons b w ih =>
    cases b with
    | false =>
      simp only [readHeader, Option.some.injEq, Prod.mk.injEq]
      rintro ⟨rfl, rfl⟩
      rfl
    | true =>
      simp only [readHeader, Option.map_eq_some_iff]
      rintro ⟨⟨a, t⟩, h, e⟩
      cases e
      rw [ih a h, putHeader]

/-- Number of bits in an index below b, with a one-bit minimum. -/
def indexWidth (b : Nat) := (b - 1).log2 + 1

theorem indexWidth_pos (b : Nat) : 0 < indexWidth b := Nat.succ_pos _

theorem indexWidth_fits (b : Nat) : b ≤ 2 ^ indexWidth b := by
  have h : b - 1 < 2 ^ indexWidth b := Nat.lt_log2_self
  omega

/-- The selected width is minimal among positive widths that fit b values. -/
theorem indexWidth_le_iff (b n : Nat) :
    indexWidth b ≤ n ↔ 0 < n ∧ b ≤ 2 ^ n := by
  unfold indexWidth
  by_cases h : b - 1 = 0
  · rw [h, Nat.log2_zero]
    have := Nat.two_pow_pos n
    omega
  · have := Nat.log2_lt (k := n) h
    omega

/-- Write a fixed number of bits, most significant first. Called on values
strictly below two to the given power. -/
private def putBits : Nat → Nat → Word → Word
  | 0, _, w => w
  | n+1, a, w =>
    if a < 2^n then false :: putBits n a w
    else true :: putBits n (a - 2^n) w

private def readBits : Nat → Word → Option (Nat × Word)
  | 0, w => some (0, w)
  | _+1, [] => none
  | n+1, b :: w =>
    (readBits n w).map fun (a, rest) => (if b then 2^n + a else a, rest)

private theorem bits_length (n a : Nat) (w : Word) :
    (putBits n a w).length = n + w.length := by
  induction n generalizing a with
  | zero => simp [putBits]
  | succ n ih =>
    rw [putBits]
    split <;> simp only [List.length_cons, ih] <;> omega

private theorem read_putBits (n a : Nat) (w : Word) (h : a < 2^n) :
    readBits n (putBits n a w) = some (a, w) := by
  induction n generalizing a with
  | zero =>
    simp only [Nat.pow_zero] at h
    have : a = 0 := by omega
    subst a
    rfl
  | succ n ih =>
    rw [Nat.pow_succ] at h
    rw [putBits]
    split
    · rw [readBits, ih _ (by assumption)]
      rfl
    · rw [readBits, ih _ (by omega)]
      simp only [Option.map_some, if_true, Option.some.injEq, Prod.mk.injEq]
      exact ⟨by omega, trivial⟩

private theorem readBits_sound (n : Nat) (w : Word) (a : Nat) (rest : Word)
    (h : readBits n w = some (a, rest)) : a < 2^n ∧ w = putBits n a rest := by
  induction n generalizing w a with
  | zero =>
    simp only [readBits, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨by decide, rfl⟩
  | succ n ih =>
    cases w with
    | nil => simp [readBits] at h
    | cons b w =>
      rw [readBits, Option.map_eq_some_iff] at h
      obtain ⟨⟨x, t⟩, read, eq⟩ := h
      cases eq
      obtain ⟨bound, rfl⟩ := ih _ _ read
      rw [Nat.pow_succ, putBits]
      cases b <;> simp <;> omega

def putIndex {b : Nat} (a : Fin b) (w : Word) : Word :=
  putBits (indexWidth b) a.val w

/-- Unused bit patterns at a non-power-of-two bound are invalid. -/
def readIndex (b : Nat) (w : Word) : Option (Fin b × Word) := do
  let (a, rest) ← readBits (indexWidth b) w
  if h : a < b then some (⟨a, h⟩, rest) else none

theorem putIndex_append {b : Nat} (i : Fin b) (x y : Word) :
    putIndex i (x ++ y) = putIndex i x ++ y := by
  have bits : ∀ n a, putBits n a (x ++ y) = putBits n a x ++ y := by
    intro n
    induction n with
    | zero => intro; rfl
    | succ n ih =>
      intro a
      simp only [putBits]
      split <;> simp [ih]
  exact bits _ _

theorem putIndex_length {b : Nat} (a : Fin b) (w : Word) :
    (putIndex a w).length = indexWidth b + w.length := bits_length ..

theorem readIndex_putIndex {b : Nat} (a : Fin b) (w : Word) :
    readIndex b (putIndex a w) = some (a, w) := by
  simp [readIndex, putIndex, read_putBits _ _ _ (Nat.lt_of_lt_of_le a.isLt (indexWidth_fits b)),
    a.isLt]

theorem readIndex_iff {b : Nat} (w : Word) (a : Fin b) (rest : Word) :
    readIndex b w = some (a, rest) ↔ w = putIndex a rest := by
  refine ⟨?_, fun h => h.symm ▸ readIndex_putIndex a rest⟩
  simp only [readIndex, bind, Option.bind_eq_some_iff]
  rintro ⟨⟨x, t⟩, read, h⟩
  split at h
  · cases h
    exact (readBits_sound _ _ _ _ read).2
  · contradiction

/-- Copy exactly k bits in player order. Only the required prefix is inspected. -/
def readMask (k : Nat) (w : Word) : Option (Vector Bool k × Word) :=
  if h : (w.take k).length = k then
    some (⟨(w.take k).toArray, by simp [h]⟩, w.drop k)
  else none

theorem readMask_iff {k : Nat} (w : Word) (v : Vector Bool k) (rest : Word) :
    readMask k w = some (v, rest) ↔ w = v.toList ++ rest := by
  constructor
  · intro h
    unfold readMask at h
    split at h
    · cases h
      simp
    · contradiction
  · rintro rfl
    have left := List.take_left (l₁ := v.toList) (l₂ := rest)
    have right := List.drop_left (l₁ := v.toList) (l₂ := rest)
    rw [Vector.length_toList] at left right
    simp [readMask, left, right, Vector.toArray_toList]

theorem readMask_append {k : Nat} (v : Vector Bool k) (rest : Word) :
    readMask k (v.toList ++ rest) = some (v, rest) :=
  (readMask_iff ..).mpr rfl

/-- Emit a binary field most significant bit first, keeping the remaining
width and the value still to encode. -/
def emitBits {σ : Type} (emit : σ → Bool → σ) : Nat → Nat → σ → σ
  | 0, _, z => z
  | n+1, x, z =>
    let p := 2^n
    if x < p then emitBits emit n x (emit z false)
    else emitBits emit n (x-p) (emit z true)

theorem emitIndex_eq {σ : Type} (emit : σ → Bool → σ) {q : Nat} (i : Fin q) (z : σ) :
    emitBits emit (indexWidth q) i.val z = (putIndex i []).foldl emit z := by
  have aux (n x : Nat) (s : σ) :
      emitBits emit n x s = (putBits n x []).foldl emit s := by
    induction n generalizing x s with
    | zero => rfl
    | succ n ih =>
      rw [emitBits,putBits]
      split <;> simp only [List.foldl_cons,ih]
  exact aux ..

end ATL.Encoding
