import ATL.Complexity.SATLiveIndex

/-! A changed round removes at least one live slot. The additional
final round certifies equality and restores the head to −3. -/
namespace ATL.Complexity.SATBankLoop
open Encoding SATCanvas SATLive SATTableCounter SATTypeLoop SATBankRound SATIteration
open DecisionLink DecisionSeq DecisionCycle TypeElimination

theorem decrease (v ds : Word) :
    SATScatter.scatter v ds = v ∨ (SATScatter.scatter v ds).count true < v.count true := by
  induction v generalizing ds with
  | nil => exact .inl rfl
  | cons b v ih =>
    cases b with
    | false =>
      rcases ih ds with h | h <;> simp [SATScatter.scatter,h]
    | true =>
      rcases ih ds.tail with h | h <;> cases a : ds.head?.getD false <;>
        simp [SATScatter.scatter,a,h] <;> omega

variable (x : FormulaInput)
inductive Reachable : Word → Prop where
  | start : Reachable (flags x)
  | next {v} : Reachable v → Reachable (step x v)

theorem invariant {v : Word} (h : Reachable x v) :
    Fits x v ∧ (rows x v).Sublist (types x.tree) := by
  induction h with
  | start => exact ⟨SATTypeRead.length x,by rw [SATLive.initial]; exact .refl _⟩
  | next h ih =>
    rw [SATLive.round]
    exact ⟨fits x _ ih.1,(prune_sublist ..).trans ih.2⟩

theorem fixed (v : Word) (e : step x v = v) (n : Nat) : run x n v = v := by
  induction n with
  | zero => rfl
  | succ n ih => rw [SATIteration.run,e,ih]

variable {m : Nat} (M : Machine m space) (C : Nat)
def Checks := ∀ v, Reachable x v → SATLiveIndex.RowTest x v M C
def machine := loop (stop space true) (SATBankRound.machine M)
def price (b r c : Nat) := SATBankRound.budget b r c + 2
def budget (b r c : Nat) := (r+1)*price b r c

local notation "B" => List.length (encodeFormula x)
local notation "R" => (2^(dim x))

theorem iterate (test : Checks x M C) (n : Nat) (v : Word) (h : Reachable x v)
    (room : v.count true ≤ n) :
    ∃ t ≤ (n+1)*price B R C,
      Call (machine M) (-3) (ready x v) t true (-3) (ready x (run x n v)) := by
  induction n generalizing v with
  | zero | succ n ih =>
    have ok := (invariant x h).1
    obtain ⟨_,le,p⟩ := SATLiveIndex.round x v M C (test v h) ok
    rw [show v.length = R from ok] at le
    rw [Nat.succ_mul]
    rcases (show step x v = v ∨ (step x v).count true < v.count true from
      decrease v (decisions x (rows x v))) with e | lt
    · rw [e,bne_self_eq_false] at p
      rw [fixed x v e]
      exact ⟨_,by unfold price; omega,DecisionCycle.done (stopped _ _ true) p⟩
    first
    | omega
    | have diff : v ≠ step x v := by intro eq; rw [← eq] at lt; omega
      rw [show (v != step x v) = true by simp [diff]] at p
      obtain ⟨_,ht,q⟩ := ih _ (.next h) (by omega)
      rw [SATIteration.run]
      refine ⟨_,?_,again (stopped _ _ true) p q⟩
      unfold price at ht ⊢
      omega

theorem call (test : Checks x M C) :
    ∃ t ≤ budget B R C, Call (machine M) (-3) (ready x (flags x)) t true (-3)
      (ready x (SATIteration.final x)) := by
  apply iterate x M C test R _ .start
  exact Nat.le_trans (List.count_le_length ..) (Nat.le_of_eq (SATTypeRead.length x))

end ATL.Complexity.SATBankLoop
