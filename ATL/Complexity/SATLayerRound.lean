import ATL.Complexity.SATLayerSweep

/-! Roll back the original bank and commit the new witness bits.
Only a change in the witness bank requests another round. -/
namespace ATL.Complexity.SATLayerRound
open Encoding SATLayerTape SATBankTape SATLive SATTableCounter SATChoices
open DecisionLink DecisionSeq TypeElimination.Voting
open SATLayerCell (bits state)

def finish := BooleanLink.machine (fun _ y => y) (original SATChildRestore.machine)
  (layer SATBankCommit.machine)
def machine := follow SATLayerSweep.machine finish
def budget (n r : Nat) := r*SATLayerSweep.price n r + (4*r+6)

variable (x : FormulaInput) (e : Eventuality x.players x.atoms) (v : Word) (o h : Nat)
local notation "B" => List.length (encodeFormula x)
local notation "Z" => SATMaskTrace.zero (SATTableCounter.dim x)
local notation "old" => bits x e v h
local notation "out" => bits x e v (h+1)

def stage := board o (SATBankRound.ready x v) (SATBankRound.ready x old)

theorem initial : state x e v o h Z [] = stage x e v o h := by
  rw [state,atRow,atRow,SATSnapshot.empty,SATSnapshot.empty]
  rfl

theorem commit :
    Call finish (-3) (state x e v o h Z out) (4*v.length+6) (old != out) (-3)
      (stage x e v o (h+1)) := by
  have len := SATLayerCell.length x e v (h+1)
  have p := SATLayerTape.live o (atRow x Z old out) (SATChildRestore.call x Z v out len)
  have q := working o (SATBankRound.ready x v) (SATBankCommit.call x Z old out
    (by rw [len,SATLayerCell.length]))
  rw [show 4*v.length+6 = 2*(out).length+3+(2*(out).length+3) by omega]
  exact BooleanLink.call (fun _ y => y) p q

theorem call (pos : 0 < x.players) (reach : SATBankLoop.Reachable x v)
    (atO : SATSite.At x o (SATWitnessPort.target x e).2) :
    ∃ t ≤ budget B v.length, Call machine (-3) (stage x e v o h) t (old != out)
      (-3) (stage x e v o (h+1)) := by
  have fits := (SATBankLoop.invariant x reach).1
  obtain ⟨_,le,p⟩ := SATLayerSweep.run x e v o h pos reach atO (SATMaskTrace.full (dim x))
    rfl 0 rfl (by rw [count,Nat.zero_add]; exact Eq.symm fits)
  rw [count,← (show v.length = _ from fits)] at le
  rw [List.take_zero,initial] at p
  exact ⟨_,by unfold budget; omega,pass p (commit x e v o h)⟩

end ATL.Complexity.SATLayerRound
