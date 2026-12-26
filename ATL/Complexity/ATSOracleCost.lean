import ATL.Complexity.ATSOracleRun

/-! MC-011. Cost of the evaluator from a parsed source with
indexed labels, masks and syntax. The wire length bounds the
arguments even for unreduced lists. No run of the profile-based
validator or of the explicit compiler is part of the algorithm. -/
namespace ATL.Complexity.ATSOracle
open Encoding
variable (x : Source) (ask : Ask x)

def size := (Listed.Wire.encode x).length

theorem nodes_le :
    x.formula.decode.nodeCount ≤ size x := by
  have b := (Listed.Wire.fits x).framing
  unfold Listed.Source.framing at b
  have := nodes_le_payload x.formula (indexWidth x.atoms.val)
  unfold size
  omega

theorem batches_le (f : Tree x) :
    batches x f ≤ f.decode.nodeCount * x.states.val := by
  have pos := x.states.property
  induction f <;>
    simp only [batches,InputFormula.decode,Formula.nodeCount,Nat.add_mul,Nat.one_mul] <;> omega

theorem run_calls :
    (run x ask).calls = batches x x.formula * x.states.val := evaluate_calls x ask _

theorem run_work :
    (run x ask).work =
      x.formula.decode.nodeCount * (8*x.states.val+9) + batches x x.formula * roundWork x + 1 := by
  simp only [run,evaluate_work]

theorem batch_cap : batches x x.formula ≤ (size x)^2 := by
  rw [Nat.pow_two]
  exact Nat.le_trans (batches_le x _) (Nat.mul_le_mul (nodes_le x) (Listed.Wire.fits x).states)

theorem call_cap : (run x ask).calls ≤ (size x)^3 := by
  rw [run_calls,Nat.pow_succ]
  exact Nat.mul_le_mul (batch_cap x) (Listed.Wire.fits x).states

theorem round_cap : roundWork x ≤ 32*(size x+1)^2 := by
  have s : x.states.val ≤ size x := (Listed.Wire.fits x).states
  have p : x.players.val ≤ size x := (Listed.Wire.fits x).players
  have b : 4*(x.players.val+x.states.val)+24 ≤ 24*(size x+1) := by omega
  have e : x.states.val * (4*(x.players.val+x.states.val)+24) ≤ 24*(size x+1)^2 := by
    refine Nat.le_trans (Nat.mul_le_mul (Nat.le_succ_of_le s) b) ?_
    apply Nat.le_of_eq
    rw [Nat.pow_two,Nat.succ_eq_add_one]
    ac_rfl
  have z : 1 ≤ (size x+1)^2 := Nat.one_le_pow _ _ (by omega)
  unfold roundWork
  omega

theorem work_cap : (run x ask).work ≤ 64*(size x+1)^4 := by
  have s : x.states.val ≤ size x := (Listed.Wire.fits x).states
  have u : x.formula.decode.nodeCount * (8*x.states.val+9) ≤ 9*(size x+1)^2 := by
    have d : 8*x.states.val+9 ≤ 9*(size x+1) := by omega
    refine Nat.le_trans (Nat.mul_le_mul (Nat.le_succ_of_le (nodes_le x)) d) ?_
    apply Nat.le_of_eq
    rw [Nat.pow_two,Nat.succ_eq_add_one]
    ac_rfl
  have v : batches x x.formula * roundWork x ≤ 32*(size x+1)^4 := by
    have a := Nat.le_trans (batch_cap x) (Nat.pow_le_pow_left (Nat.le_succ _) 2)
    refine Nat.le_trans (Nat.mul_le_mul a (round_cap x)) ?_
    apply Nat.le_of_eq
    rw [show 4 = 2+2 from rfl,Nat.pow_add]
    ac_rfl
  have a : (size x+1)^2 ≤ (size x+1)^4 := Nat.pow_le_pow_right (by omega) (by decide)
  have z : 1 ≤ (size x+1)^2 := Nat.one_le_pow _ _ (by omega)
  rw [run_work]
  omega

theorem run_bound :
    (run x ask).calls ≤ (Listed.Wire.encode x).length^3 ∧
    (run x ask).work ≤ 64*((Listed.Wire.encode x).length+1)^4 :=
  ⟨call_cap x ask,work_cap x ask⟩

/-- B is an independently justified allowance per oracle query,
for example for writing a different representation of the query. -/
theorem with_adapter (B : Nat) :
    (run x ask).work + (run x ask).calls * B ≤ 64*(size x+1)^4 + (size x)^3 * B :=
  Nat.add_le_add (work_cap x ask) (Nat.mul_le_mul_right _ (call_cap x ask))

end ATL.Complexity.ATSOracle
