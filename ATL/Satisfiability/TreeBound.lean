import ATL.Satisfiability.TreeMeter

/-! Composition for the actual projected ATL solver. This counts logical
probes in an eager implementation, not bits or instructions executed by
a transducer. -/
namespace ATL.TreeAutomaton.Eval
open AlternatingTree FinalTree Model.Moore
variable {n p : Nat}

def boundPower (n m : Nat) := Data.exponent (2*m) m (directions n m)
def timed (f : InputFormula n p) := (instanceData f).measured

theorem timed_out (f : InputFormula n p) : (timed f).out = search f :=
  (instanceData f).measured_out

theorem timed_bound (f : InputFormula n p) :
    (timed f).probes ≤ 2 ^ boundPower n f.decode.nodeCount := by
  have b := Nat.le_trans (instanceData f).measured_le
    (Data.exponential (alphabet_bound f))
  rw [states_count] at b
  conv at b => rhs; rw [projected_length]
  exact b

theorem timed_correct (players : 0 < n) (f : InputFormula n p) :
    ((timed f).out = true ↔ ConcurrentSat players f.decode) ∧
    (timed f).probes ≤ 2 ^ boundPower n f.decode.nodeCount :=
  ⟨by rw [timed_out,search_iff players],timed_bound f⟩

theorem pairs_count (f : InputFormula n p) :
    (Cell.codes (instanceData f).states).length = 3 ^ (2*f.decode.nodeCount) := by
  rw [Cell.count,states_count]

theorem input_choices (f : InputFormula n p) :
    let m := f.decode.nodeCount
    let h := 2*m
    (choices (instanceData f).states (instanceData f).alphabet (directions n m)).length ≤
      2 ^ (m + h * (directions n m * h)) := by
  dsimp only
  rw [choice_count,states_count,Nat.pow_add]
  exact Nat.mul_le_mul_right _ (alphabet_bound f)

end ATL.TreeAutomaton.Eval
