import ATL.Complexity.SATLayerStable

/-! Stop on the first unchanged round, including the final equality
check if every preceding height added a new witness. -/
namespace ATL.Complexity.SATLayerLoop
open Encoding SATLayerTape SATBankTape SATLive SATTableCounter SATChoices
open DecisionLink DecisionSeq TypeElimination.Voting
open SATLayerCell (bits)
open SATLayerRound (stage)

def machine := DecisionCycle.loop (stop SATLayerTape.width true) SATLayerRound.machine
def price (n r : Nat) := SATLayerRound.budget n r + 2
def budget (n r : Nat) := (r+1)*price n r

variable (x : FormulaInput) (e : Eventuality x.players x.atoms) (v : Word) (o h : Nat)
local notation "B" => List.length (encodeFormula x)
local notation "Z" => SATMaskTrace.zero (SATTableCounter.dim x)
local notation "R" => List.length (rows x v)
local notation "L" => bits x e v

theorem iterate (pos : 0 < x.players) (reach : SATBankLoop.Reachable x v)
    (atO : SATSite.At x o (SATWitnessPort.target x e).2)
    (n : Nat) (room : h+n = R) :
    ∃ t ≤ (n+1)*price B v.length,
      Call machine (-3) (stage x e v o h) t true (-3) (stage x e v o R) := by
  induction n generalizing h with
  | zero | succ n ih =>
    obtain ⟨_,le,p⟩ := SATLayerRound.call x e v o h pos reach atO
    rw [Nat.succ_mul]
    by_cases eq : L h = L (h+1)
    · have fin : L h = L R := by rw [← room]; exact SATLayerStable.fixed x e v h _ eq
      have dest : stage x e v o (h+1) = stage x e v o R := by
        unfold stage
        rw [← eq,fin]
      rw [dest,← eq,bne_self_eq_false] at p
      exact ⟨_,by unfold price; omega,DecisionCycle.done (stopped _ _ true) p⟩
    first
    | exact (eq (by rw [show h = R by omega]; exact SATLayerStable.stable x e v)).elim
    | rw [show (L h != L (h+1)) = true by simp [eq]] at p
      obtain ⟨_,ht,q⟩ := ih (h+1) (by omega)
      exact ⟨_,by unfold price at ht ⊢; omega,DecisionCycle.again (stopped _ _ true) p q⟩

theorem call (pos : 0 < x.players) (reach : SATBankLoop.Reachable x v)
    (atO : SATSite.At x o (SATWitnessPort.target x e).2) :
    ∃ t ≤ budget B v.length,
      Call machine (-3) (stage x e v o 0) t true (-3) (stage x e v o R) := by
  obtain ⟨_,le,p⟩ := iterate x e v o 0 pos reach atO R (by omega)
  have cap : R ≤ v.length := by
    have aux {α : Type} (xs : List α) (w : Word) : (pick xs w).length ≤ w.length := by
      induction xs generalizing w with
      | nil => simp [pick]
      | cons a xs ih =>
        cases w with
        | nil => simp [pick]
        | cons b w => cases b <;> simp [pick] <;> have := ih w <;> omega
    exact aux _ _
  exact ⟨_,Nat.le_trans le (Nat.mul_le_mul_right _ (Nat.succ_le_succ cap)),p⟩

end ATL.Complexity.SATLayerLoop
