import ATL.Encoding.WordEval

/-! Polynomial event bounds in the bit length of the pointed game word.
These are not time bounds for a one-tape implementation. -/
namespace ATL.Encoding.WordBounds
open WordEval Instructions RegionEval StackBounds

variable {w : Word} {x : GameInput}

structure Limits (n : Nat) (r : Result) : Prop where
  program : 3 * r.instructions ≤ n
  passes : 3 * r.sweeps ≤ n^2
  table : 3 * r.probes ≤ n^3

theorem square {n a b : Nat} (ha : 3*a ≤ n) (hb : b ≤ n) :
    3*(a*b) ≤ n^2 := by
  rw [← Nat.mul_assoc,Nat.pow_two]
  exact Nat.mul_le_mul ha hb

theorem cube {n a b c : Nat} (ha : 3*a ≤ n) (hb : b ≤ n) (hc : c ≤ n) :
    3*(a*b*c) ≤ n^3 := by
  rw [← Nat.mul_assoc,Nat.pow_succ]
  exact Nat.mul_le_mul (square ha hb) hc

theorem result (h : decodeGame w = some x) : Limits w.length (summary x) := by
  have fit := GameBounds.decoded h
  refine ⟨fit.nodes,?_,?_⟩
  · exact Nat.le_trans (Nat.mul_le_mul_left 3 (rounds_le x.states.property x.formula))
      (square fit.nodes fit.states)
  · exact Nat.le_trans (Nat.mul_le_mul_left 3 (probes_le x x.formula))
      (cube fit.nodes fit.states fit.transitions)

theorem boundaries (h : decodeGame w = some x)
    (a b : List (Op x.players.val x.atoms.val)) (eq : (code x.formula).reverse = a ++ b) :
    ∃ st, RegionStack.run x a [] = some st ∧
      3 * (st.length * x.states.val) ≤ w.length^2 ∧
      3 * sweeps st ≤ w.length^2 ∧ 3 * work st ≤ w.length^3 := by
  have fit := GameBounds.decoded h
  obtain ⟨st,run,bits,sw,pr⟩ := limits x x.formula a b eq
  have sq := square fit.nodes fit.states
  exact ⟨st,run,Nat.le_trans (Nat.mul_le_mul_left 3 bits) sq,
    Nat.le_trans (Nat.mul_le_mul_left 3 sw) sq,
    Nat.le_trans (Nat.mul_le_mul_left 3 pr) (cube fit.nodes fit.states fit.transitions)⟩

/-- Failed validation has no evaluation report. A false answer on a
well-formed instance still comes with the complete accounting. -/
theorem all_words (w : Word) :
    decideWord w = modelCheck w ∧ (measure w).1 ≤ w.length+1 ∧
    match (measure w).2 with
    | none => decodeGame w = none
    | some r => (measure w).1 ≤ w.length ∧ Limits w.length r ∧ r.value = modelCheck w := by
  refine ⟨correct w,(GameCost.validation w).2,?_⟩
  rw [measured]
  cases h : decodeGame w with
  | none => rfl
  | some x =>
    have ok : GameCost.answer (GameCost.scan w) = true := by
      rw [(GameCost.validation w).1,h]; rfl
    exact ⟨GameCost.valid_bound ok,result h,by rw [modelCheck,h]; rfl⟩

end ATL.Encoding.WordBounds
