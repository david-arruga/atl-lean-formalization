import ATL.Complexity.SATLayerBoundary

/-! A restoring per-eventuality test with the caller's row frozen.
The same control handles both reach and escape at every input size. -/
namespace ATL.Complexity.SATLayerCheck
open Encoding SATLayerTape SATBankTape SATLive SATTableCounter SATChoices
open DecisionLink DecisionSeq TypeElimination.Voting
open SATLayerRound (stage)
open SATLayerResult (sheet lift)
open SATLayerBoundary

def machine := follow (lift SATLayerBoundary.start)
  (BooleanLink.machine (fun b _ => b) SATLayerAnswer.machine (lift finish))
def budget (n r : Nat) := SATLayerLoop.budget n r + 4*r+2*n+16

variable (x : FormulaInput) (e : Eventuality x.players x.atoms) (v : Word) (o h : Nat)
local notation "B" => List.length (encodeFormula x)
local notation "Z" => SATMaskTrace.zero (SATTableCounter.dim x)
variable (p d : Word) (i : Fin (rows x v).length)
local notation "R" => List.length (rows x v)
local notation "a" => atRow x p v d
local notation "L" => SATLayerCell.bits x e v

theorem call (pos : 0 < x.players) (reach : SATBankLoop.Reachable x v)
    (atO : SATSite.At x o (SATWitnessPort.target x e).2)
    (cur : SATLiveChecks.Current x v d p i) :
    let s := sheet a (blank x v)
    ∃ t ≤ budget B v.length, Call machine o s t
      (Eventuality.hasWitness x.tree e (rows x v) i) o s := by
  obtain ⟨_,le,z⟩ := SATLayerAnswer.call x e v o p d i pos reach atO cur
  have b := SATLayerResult.run a (enter x e v o atO)
  have f := SATLayerResult.run a (leave x e v o R)
  have := Nat.le_trans atO.bounds.1 atO.bounds.2
  exact ⟨_,by unfold budget; omega,pass b (BooleanLink.call (fun y _ => y) z f)⟩

end ATL.Complexity.SATLayerCheck
