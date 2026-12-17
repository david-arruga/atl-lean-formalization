import ATL.Complexity.SATMatrixRound

/-! Prune through the stationary round on the paired alphabet. -/
namespace ATL.Complexity.SATMatrixLoop
open Encoding SATLive SATTableCounter SATTypeLoop SATIteration SATBankLoop SATPairLayout
open DecisionLink DecisionSeq DecisionCycle

variable (x : FormulaInput)
variable {m : Nat} (M : Machine m SATMatrixTape.width) (C : Nat)
def Checks := ∀ v, Reachable x v → SATMatrixRound.RowTest M x v C
def machine := loop (stop SATMatrixTape.width true) (SATMatrixRound.machine M)
def ready (x : FormulaInput) (v : Word) := SATMatrixRound.stage x v

local notation "B" => List.length (encodeFormula x)
local notation "R" => (2^(dim x))

theorem iterate (test : Checks x M C) (n : Nat) (v : Word) (h : Reachable x v)
    (room : v.count true ≤ n) :
    ∃ t ≤ (n+1)*SATBankLoop.price B R C,
      Call (machine M) (-3) (ready x v) t true (-3) (ready x (run x n v)) := by
  induction n generalizing v with
  | zero | succ n ih =>
    have ok := (invariant x h).1
    obtain ⟨_,le,p⟩ := SATMatrixRound.round M x v C (test v h) ok
    rw [show v.length = R from ok] at le
    rw [Nat.succ_mul]
    rcases (show step x v = v ∨ (step x v).count true < v.count true from
      decrease v (decisions x (rows x v))) with e | lt
    · rw [e,bne_self_eq_false] at p
      rw [fixed x v e]
      exact ⟨_,by unfold SATBankLoop.price; omega,DecisionCycle.done (stopped _ _ true) p⟩
    first
    | omega
    | have diff : v ≠ step x v := by intro eq; rw [← eq] at lt; omega
      rw [show (v != step x v) = true by simp [diff]] at p
      obtain ⟨_,ht,q⟩ := ih _ (.next h) (by omega)
      rw [SATIteration.run]
      refine ⟨_,?_,again (stopped _ _ true) p q⟩
      unfold SATBankLoop.price at ht ⊢
      omega

theorem call (test : Checks x M C) :
    ∃ t ≤ budget B R C, Call (machine M) (-3) (ready x (flags x)) t true (-3)
      (ready x (SATIteration.final x)) := by
  apply iterate x M C test R _ .start
  exact Nat.le_trans (List.count_le_length ..) (Nat.le_of_eq (SATTypeRead.length x))

end ATL.Complexity.SATMatrixLoop
