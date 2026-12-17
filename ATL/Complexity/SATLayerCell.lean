import ATL.Complexity.SATLayerTape

/-! Address a temporal occurrence from the row delimiter.
The answer is the next scattered layer at the original live index. -/
namespace ATL.Complexity.SATLayerCell
open Encoding SATLayerTape SATBankTape SATLive SATTableCounter SATChoices
open DecisionLink DecisionSeq TypeElimination.Voting

def machine := follow (job SATDirectionTape.jump)
  (follow (marker SATDirectionMark.seek) (job SATDirectionCell.machine))
def cost (n : Nat) := n+4+2^(20*n+55)

variable (x : FormulaInput) (e : Eventuality x.players x.atoms) (v : Word) (o h : Nat)
local notation "B" => List.length (encodeFormula x)
local notation "Z" => SATMaskTrace.zero (SATTableCounter.dim x)

def bits := SATScatter.scatter v (SATWitnessLayers.buffers x e (rows x v) h).1
def state (w d : Word) := board o (atRow x Z v d) (atRow x w (bits x e v h) d)

theorem length : (bits x e v h).length = v.length := SATScatter.length ..

theorem start (a b : Sheet) :
    Call (job SATDirectionTape.jump) (-3) (board o a b) 3 true 0 (board o a b) :=
  active o a (SATDirectionTape.advance SATDirectionMark.empty SATMatrixLayout.zero (SATChildView.clean b))

theorem seek (a b : Sheet) :
    Call (marker SATDirectionMark.seek) 0 (board o a b) (o+1) true o (board o a b) :=
  pin a (wrap b) (SATDirectionMark.find o true)

theorem call (pos : 0 < x.players) (reach : SATBankLoop.Reachable x v)
    (atO : SATSite.At x o (SATWitnessPort.target x e).2)
    (w d : Word) (hit : (masks (dim x))[d.length]? = some w)
    (yes : v[d.length]? = some true) :
    let s := state x e v o h w d
    ∃ t ≤ cost B, Call machine (-3) s t ((bits x e v (h+1))[d.length]?.getD false) (-3) s := by
  obtain ⟨i,idx,_,_⟩ := SATLiveIndex.index x v yes hit
  have cur : SATLiveChecks.Current x v d w i := ⟨yes,hit,idx⟩
  have value := SATWitnessBank.lookup x v e (h+1) d w i cur
  obtain ⟨_,le,p⟩ := SATDirectionLayer.call x e v w d i pos reach cur o atO h
  change Call SATDirectionCell.machine o (wrap (atRow x w (bits x e v h) d)) _ _
    (-3) (wrap (atRow x w (bits x e v h) d)) at p
  have work := active o (atRow x Z v d) p
  have path := pass (start o (atRow x Z v d) (atRow x w (bits x e v h) d))
    (pass (seek o _ _) work)
  have := Nat.le_trans atO.bounds.1 atO.bounds.2
  dsimp only
  rw [bits,value,Option.getD_some]
  exact ⟨_,by unfold cost; omega,path⟩

end ATL.Complexity.SATLayerCell
