import ATL.Encoding.ListedExponential

/-! Compare the words, preserving the three possible results. Cost here
ends at the emitted game, before running the downstream model checker. -/
namespace ATL.Encoding.Listed.Wire

theorem target_length (x : Source) (ok : x.Valid) :
    (encodeGame x.target).length = x.framing + x.states.val * (x.atoms.val + x.players.val) +
      x.menuEntries + x.target.game.transitionCount * indexWidth x.states.val := by
  rw [x.output_length ok, GameBounds.count_eq]
  change x.framing + _ = _ + x.total (fun i => entries (x.rows i).menus) * indexWidth x.states.val
  have aux (ss : List (Fin x.states.val)) :
      (ss.map fun s => x.atoms.val + (choices (x.rows s).menus + x.players.val) +
        entries (x.rows s).menus * indexWidth x.states.val).sum =
      ss.length * (x.atoms.val + x.players.val) +
        (ss.map fun s => choices (x.rows s).menus).sum +
        (ss.map fun s => entries (x.rows s).menus).sum * indexWidth x.states.val := by
    induction ss with
    | nil => simp
    | cons s ss ih =>
      rw [List.map_cons, List.sum_cons, ih, List.length_cons, Nat.succ_mul ss.length,
        List.map_cons, List.sum_cons, List.map_cons, List.sum_cons,
        Nat.add_mul (entries (x.rows s).menus)]
      omega
  unfold Source.menuEntries Source.total
  rw [aux, List.length_finRange]
  omega

theorem length_balance (x : Source) (ok : x.Valid) :
    (encodeGame x.target).length + x.menuEntries +
      x.memberships * (1 + indexWidth x.states.val) =
    (encode x).length + x.target.game.transitionCount * indexWidth x.states.val := by
  rw [target_length x ok, length]
  omega

theorem compact_bound {w v : Word} (h : (execute w).1 = .emitted v) :
    v.length ≤ w.length + w.length * 2^(w.length / 4) * indexWidth w.length := by
  rw [erasure, emitted_iff] at h
  obtain ⟨x, rfl, ok, rfl⟩ := h
  have le : indexWidth x.states.val ≤ indexWidth (encode x).length :=
    (indexWidth_le_iff ..).mpr ⟨indexWidth_pos _, Nat.le_trans (fits x).states (indexWidth_fits _)⟩
  have rows := Nat.mul_le_mul (valid_cap (roundTrip x) ok) le
  have balance := length_balance x ok
  omega

def decideWord (w : Word) : Option Bool :=
  match (execute w).1 with
  | .emitted v => some (modelCheck v)
  | _ => none

theorem decide_eq (w : Word) : decideWord w = check w := by
  rw [decideWord, erasure, check]
  cases run w <;> rfl

theorem decide_none (w : Word) :
    decideWord w = none ↔ decode w = none ∨ ∃ x, w = encode x ∧ ¬ x.Valid := by
  rw [decide_eq, check, ← malformed_iff, ← invalid_iff]
  cases run w <;> simp

theorem decide_some (w : Word) (b : Bool) :
    decideWord w = some b ↔ ∃ (x : Source) (ok : x.Valid),
      w = encode x ∧ (b = true ↔ (x.system ok).toModel.Satisfies x.formula.decode x.start) := by
  rw [decide_eq, check]
  constructor
  · split <;> intro h
    · rename_i v e
      obtain ⟨x,rfl,ok,rfl⟩ := (emitted_iff ..).mp e
      cases h
      exact ⟨x,ok,rfl,modelCheck_encode _⟩
    · contradiction
  · rintro ⟨x,ok,rfl,h⟩
    rw [(emitted_iff ..).mpr ⟨x,rfl,ok,rfl⟩]
    exact congrArg some (Bool.eq_iff_iff.mpr ((modelCheck_encode _).trans h.symm))

/-- The semantics may use any independently supplied legal resolver.
The binary execution does not take this function as an input. -/
theorem end_to_end (x : Source)
    (f : (s : Fin x.states.val) → (x.rows s).Profile → Fin x.states.val)
    (spec : ∀ s j t, (x.rows s).common j t ↔ t = f s j) :
    ∃ v, (execute (encode x)).1 = .emitted v ∧ decodeGame v = some x.target ∧
      (x.interpretation f spec).toModel = x.target.game.toModel ∧
      (decideWord (encode x) = some true ↔
        (x.interpretation f spec).toModel.Satisfies x.formula.decode x.start) ∧
      (execute (encode x)).2.total ≤ 2^(4*(encode x).length+6) := by
  obtain ⟨v,hv,hd,hm,hq⟩ := x.faithful f spec
  have out : (execute (encode x)).1 = .emitted v := by rw [erasure, run_encode, hv]
  refine ⟨v,out,hd,hm,?_,exponential _⟩
  simp only [decideWord, out, Option.some.injEq, hq]

end ATL.Encoding.Listed.Wire
