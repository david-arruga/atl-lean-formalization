import ATL.Encoding.Fields
import ATL.Satisfiability.CTLReduction

/-! Prefix encoding of the six original ATL constructors.
The suffix parameter avoids repeated concatenation of encoded subtrees.
The parser's depth limit ensures totality even on malformed inputs. -/
namespace ATL.Encoding
variable {k p : Nat}

/-- Prepend a formula tree to a suffix using the supplied signature. -/
def putTree : InputFormula k p → Word → Word
  | .atom a, w => false :: false :: false :: putIndex a w
  | .neg f, w => false :: false :: true :: putTree f w
  | .disj f g, w => false :: true :: false :: putTree f (putTree g w)
  | .next c f, w => false :: true :: true :: (c.toList ++ putTree f w)
  | .always c f, w => true :: false :: false :: (c.toList ++ putTree f w)
  | .until c f g, w => true :: false :: true :: (c.toList ++ putTree f (putTree g w))

theorem putTree_append (f : InputFormula k p) (x y : Word) :
    putTree f (x ++ y) = putTree f x ++ y := by
  induction f generalizing x with
  | atom a => simp [putTree, putIndex_append]
  | _ => simp only [putTree, *, List.cons_append, List.append_assoc]

/-- The mask and atom fields realize the previous abstract payload count exactly. -/
theorem putTree_length (f : InputFormula k p) (w : Word) :
    (putTree f w).length = f.payloadBits (indexWidth p) + w.length := by
  induction f generalizing w <;>
    simp only [putTree, InputFormula.payloadBits, List.length_cons, List.length_append,
      Vector.length_toList, putIndex_length, *] <;> omega

theorem nodes_le_payload (f : InputFormula k p) (width : Nat) :
    3 * f.decode.nodeCount ≤ f.payloadBits width := by
  induction f <;> simp only [InputFormula.decode, InputFormula.payloadBits, Formula.nodeCount] <;>
    omega

/-- Parse one tree with a bound on recursive nesting. Siblings receive
the same depth budget. The second starts at the suffix left by the first. -/
def readTreeAux (k p : Nat) : Nat → Word → Option (InputFormula k p × Word)
  | 0, _ => none
  | n+1, w =>
    match w with
    | false :: false :: false :: xs => do
      let (a, rest) ← readIndex p xs
      some (.atom a, rest)
    | false :: false :: true :: xs => do
      let (f, rest) ← readTreeAux k p n xs
      some (.neg f, rest)
    | false :: true :: false :: xs => do
      let (f, ys) ← readTreeAux k p n xs
      let (g, rest) ← readTreeAux k p n ys
      some (.disj f g, rest)
    | false :: true :: true :: xs => do
      let (c, ys) ← readMask k xs
      let (f, rest) ← readTreeAux k p n ys
      some (.next c f, rest)
    | true :: false :: false :: xs => do
      let (c, ys) ← readMask k xs
      let (f, rest) ← readTreeAux k p n ys
      some (.always c f, rest)
    | true :: false :: true :: xs => do
      let (c, ys) ← readMask k xs
      let (f, zs) ← readTreeAux k p n ys
      let (g, rest) ← readTreeAux k p n zs
      some (.until c f g, rest)
    | _ => none

theorem readTreeAux_putTree (f : InputFormula k p) (w : Word) (n : Nat)
    (bound : f.decode.nodeCount ≤ n) :
    readTreeAux k p n (putTree f w) = some (f, w) := by
  induction f generalizing w n with
  | atom a =>
    cases n with
    | zero => simp [InputFormula.decode, Formula.nodeCount] at bound
    | succ n => simp [putTree, readTreeAux, readIndex_putIndex]
  | neg f ih | next _ f ih | always _ f ih =>
    simp only [InputFormula.decode, Formula.nodeCount] at bound
    cases n with
    | zero => omega
    | succ n =>
      simp [putTree, readTreeAux, readMask_append, ih w n (by omega)]
  | disj f g ih jh | «until» _ f g ih jh =>
    simp only [InputFormula.decode, Formula.nodeCount] at bound
    cases n with
    | zero => omega
    | succ n =>
      simp [putTree, readTreeAux, readMask_append, ih (putTree g w) n (by omega), jh w n (by omega)]

theorem readTreeAux_sound (n : Nat) (w : Word) (f : InputFormula k p) (rest : Word)
    (h : readTreeAux k p n w = some (f, rest)) : w = putTree f rest := by
  induction n generalizing w f rest with
  | zero => simp [readTreeAux] at h
  | succ n ih =>
    unfold readTreeAux at h
    split at h <;> try contradiction
    all_goals simp only [bind, Option.bind_eq_some_iff] at h
    · obtain ⟨⟨a, t⟩, ha, e⟩ := h
      cases e
      rw [(readIndex_iff ..).mp ha, putTree]
    · obtain ⟨⟨x, t⟩, hx, e⟩ := h
      cases e
      rw [ih _ _ _ hx, putTree]
    · obtain ⟨⟨x, t⟩, hx, ⟨y, u⟩, hy, e⟩ := h
      cases e
      dsimp only at hy
      rw [ih _ _ _ hx, ih _ _ _ hy, putTree]
    · obtain ⟨⟨c, t⟩, hc, ⟨x, u⟩, hx, e⟩ := h
      cases e
      dsimp only at hx
      rw [(readMask_iff ..).mp hc, ih _ _ _ hx, putTree]
    · obtain ⟨⟨c, t⟩, hc, ⟨x, u⟩, hx, e⟩ := h
      cases e
      dsimp only at hx
      rw [(readMask_iff ..).mp hc, ih _ _ _ hx, putTree]
    · obtain ⟨⟨c, t⟩, hc, ⟨x, u⟩, hx, ⟨y, v⟩, hy, e⟩ := h
      cases e
      dsimp only at hx hy
      rw [(readMask_iff ..).mp hc, ih _ _ _ hx, ih _ _ _ hy, putTree]

/-- Each constructor consumes at least three bits. -/
def readTree (k p : Nat) (w : Word) : Option (InputFormula k p × Word) :=
  readTreeAux k p (w.length / 3) w

theorem readTree_putTree (f : InputFormula k p) (w : Word) :
    readTree k p (putTree f w) = some (f, w) := by
  apply readTreeAux_putTree
  rw [putTree_length]
  have := nodes_le_payload f (indexWidth p)
  omega

theorem readTree_iff (w : Word) (f : InputFormula k p) (rest : Word) :
    readTree k p w = some (f, rest) ↔ w = putTree f rest :=
  ⟨readTreeAux_sound _ _ _ _, fun h => h.symm ▸ readTree_putTree f rest⟩

/-- No ambiguity between a tree and the following data. -/
theorem putTree_inj {f g : InputFormula k p} {x y : Word} :
    putTree f x = putTree g y ↔ f = g ∧ x = y := by
  constructor
  · intro h
    have same := congrArg (readTree k p) h
    simpa only [readTree_putTree, Option.some.injEq, Prod.mk.injEq] using same
  · rintro ⟨rfl, rfl⟩
    rfl

/-- The CTL translation's payload theorem now counts actual bits. -/
theorem ctl_payload_length (f : CTL.Formula (Fin p)) :
    (putTree f.toInput []).length = f.payloadBits (indexWidth p) := by
  rw [putTree_length, CTL.Formula.toInput_payloadBits, List.length_nil, Nat.add_zero]

end ATL.Encoding
