import ATL.Complexity.SATLive

/-! A fixed-slot elimination algorithm, including the final root
test. The number of rounds is the number of possible subset masks. -/
namespace ATL.Complexity.SATIteration
open Encoding SATLive SATChoices SATTypeLoop SATTableCounter TypeElimination

variable (x : FormulaInput)

def run : Nat → Word → Word
  | 0,v => v
  | n+1,v => run n (step x v)

def final := run x (2^(dim x)) (flags x)
def accepts (v : Word) := (rows x v).any fun r => decide (x.tree ∈ r)

theorem agreement (n : Nat) (v : Word) :
    rows x (run x n v) = rounds x.tree n (rows x v) := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih => rw [run,ih,SATLive.round,rounds]

theorem width (n : Nat) (v : Word) : (run x n v).length = v.length := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih => rw [run,ih,step,SATScatter.length]

theorem stable : rows x (final x) = survivors x.tree := by
  have cap : (types x.tree).length ≤ 2^(dim x) := by
    rw [← SATLive.initial x,rows,← SATLive.size x]
    have h {α : Type} (xs : List α) (bs : Word) : (pick xs bs).length ≤ xs.length := by
      induction xs generalizing bs with
      | nil => cases bs <;> simp [pick]
      | cons a xs ih =>
        cases bs with
        | nil => simp [pick]
        | cons b bs => cases b <;> simp [pick] <;> have := ih bs <;> omega
    exact h _ _
  rw [final,agreement,SATLive.initial,rounds_survivors _ _ cap]

theorem decision (pos : 0 < x.players) : accepts x (final x) = x.sat := by
  rw [accepts,stable,FormulaInput.sat,decide_eq_true pos,Bool.true_and,rejects,Bool.not_not]

end ATL.Complexity.SATIteration
