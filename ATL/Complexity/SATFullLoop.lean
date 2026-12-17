import ATL.Complexity.SATFullRound

/-! Prune through the stationary round with the full decision test. -/
namespace ATL.Complexity.SATFullLoop
open Encoding SATCanvas SATLive SATBankTape
open SATLayerResult (W)
open SATLayerInterface (clean)
open DecisionLink DecisionSeq TypeElimination Voting
open SATTableCounter SATTypeLoop SATIteration SATBankLoop DecisionCycle

variable (x : FormulaInput)
def machine := loop (stop W true) SATFullRound.machine
def ready (x : FormulaInput) (v : Word) := clean (SATBankRound.ready x v)
local notation "C" => SATFullRow.cost (List.length (encodeFormula x))
local notation "B" => List.length (encodeFormula x)
local notation "R" => (2^(dim x))

theorem iterate (pos : 0 < x.players) (n : Nat) (v : Word) (h : Reachable x v)
    (room : v.count true ≤ n) :
    ∃ t ≤ (n+1)*SATBankLoop.price B R C,
      Call machine (-3) (ready x v) t true (-3) (ready x (run x n v)) := by
  induction n generalizing v with
  | zero | succ n ih =>
    have ok := (invariant x h).1
    obtain ⟨_,le,p⟩ := SATFullRound.call x v pos h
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

theorem call (pos : 0 < x.players) :
    ∃ t ≤ budget B R C, Call machine (-3) (ready x (flags x)) t true (-3)
      (ready x (SATIteration.final x)) := by
  apply iterate x pos R _ .start
  exact Nat.le_trans (List.count_le_length ..) (Nat.le_of_eq (SATTypeRead.length x))

end ATL.Complexity.SATFullLoop
