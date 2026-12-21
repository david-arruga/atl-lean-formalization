import ATL.Encoding.RelationPipelineVerdict

/-! Polynomial domination of the *whole* physical clock. The player
cap is fixed before the input length is quantified. -/
namespace ATL.Encoding.Listed.Relation.VM.Pipeline
open Validation

inductive Polynomial : (Nat → Nat) → Prop where
  | input : Polynomial (fun n => n)
  | const (a : Nat) : Polynomial (fun _ => a)
  | add {f g} : Polynomial f → Polynomial g → Polynomial (fun n => f n + g n)
  | mul {f g} : Polynomial f → Polynomial g → Polynomial (fun n => f n * g n)
  | power {f} (k : Nat) : Polynomial f → Polynomial (fun n => (f n)^k)

theorem dominates {f : Nat → Nat} (h : Polynomial f) : ∃ d : Nat, ∀ n, f n ≤ (n+2)^d := by
  induction h with
  | input => exact ⟨1,by simp⟩
  | const a =>
    exact ⟨a,fun n => Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self)
      (Nat.pow_le_pow_left (by omega) _)⟩
  | @add a b _ _ ha hb =>
    obtain ⟨i,u⟩ := ha
    obtain ⟨j,v⟩ := hb
    refine ⟨max i j + 1,fun n => ?_⟩
    have e := Nat.le_trans (u n) (Nat.pow_le_pow_right (by omega) (Nat.le_max_left i j))
    have g := Nat.le_trans (v n) (Nat.pow_le_pow_right (by omega) (Nat.le_max_right i j))
    rw [Nat.pow_succ]
    exact Nat.le_trans (by omega : a n + b n ≤ (n+2)^(max i j) * 2)
      (Nat.mul_le_mul_left _ (by omega))
  | mul _ _ ha hb =>
    obtain ⟨i,u⟩ := ha
    obtain ⟨j,v⟩ := hb
    exact ⟨i+j,fun n => by rw [Nat.pow_add]; exact Nat.mul_le_mul (u n) (v n)⟩
  | power k _ ih =>
    obtain ⟨i,u⟩ := ih
    exact ⟨i*k,fun n => by rw [Nat.pow_mul]; exact Nat.pow_le_pow_left (u n) k⟩

theorem indexed (K : Nat) : Polynomial (Indexed.budget K) := by
  unfold Indexed.budget Numbers.budget Initial.budget Prepare.budget
  simp only [Validation.price_eq,Unpack.budget,Streams.budget,Numeral.budget,
    Seed.time,Seed.rowTime,Seed.resetTime,Seed.cellTime,Seed.slide,Rows.budget,Rows.factor,
    Rows.price,Rows.rate,Rows.multiplier,work]
  repeat' first | exact .input | apply Polynomial.const | apply Polynomial.add |
    apply Polynomial.mul | apply Polynomial.power

theorem remainingPoly (K : Nat) : Polynomial (fun n => rest (scale K n)) := by
  simp only [rest,scale,RepeatCount.time,RepeatCount.ticks,
    Sweep.size,Sweep.budget,Sweep.lineCost,Sweep.cellCost,Sweep.resetBound,Sweep.moveCost,
    Cell.clock,Cell.budget,Nest.budget,Nest.yCost,Nest.vCost,Nest.uCost,Nest.readCost,
    Nest.menuSize,Nest.rowSize,VM.budget,stageCost,nodeBound,matchBound,layer]
  repeat' first | exact .input | apply Polynomial.const | apply Polynomial.add |
    apply Polynomial.mul | apply Polynomial.power

theorem polynomial (K : Nat) : ∃ d : Nat, ∀ n, budget K n ≤ (n+2)^d :=
  dominates (.add (.add (indexed K) (.const 1)) (remainingPoly K))

theorem uniform (K : Nat) :
    ∃ d : Nat, ∀ (back : Bool) (w : Word), ∃ t, t ≤ (w.length+2)^d ∧
      (machine K back).First (start K back w) t (target K back w) ∧
      ∀ b, result (target K back w) = some b ↔
        ∃ z, w = pair.bits z ∧ z.left.players.val ≤ K ∧
          ∃ ok : legal z, (b = true ↔ Related z back ok) := by
  obtain ⟨d,h⟩ := polynomial K
  refine ⟨d,fun back w => ?_⟩
  obtain ⟨t,g,e⟩ := first K back w
  exact ⟨t,Nat.le_trans g (h _),e,fun b => by rw [observed,limited_iff]⟩

end ATL.Encoding.Listed.Relation.VM.Pipeline
