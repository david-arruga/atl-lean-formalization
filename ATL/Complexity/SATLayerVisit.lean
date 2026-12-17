import ATL.Complexity.SATLayerCell

/-! Advance the two cursors together. The original slot determines
whether the cell runs. Both prefixes receive the same answer. -/
namespace ATL.Complexity.SATLayerVisit
open Encoding SATLayerTape SATBankTape SATLive SATTableCounter SATChoices
open DecisionLink DecisionSeq TypeElimination.Voting
open SATLayerCell (bits state)

def write (b : Bool) := follow (original (SATBankCursor.machine (some b)))
  (layer (SATLayerWrite.machine b))
def machine := PaintLink.choose write
  (follow (original (SATBankCursor.machine none)) SATLayerCell.machine)

variable (x : FormulaInput) (e : Eventuality x.players x.atoms) (v : Word) (o h : Nat)
local notation "B" => List.length (encodeFormula x)
local notation "Z" => SATMaskTrace.zero (SATTableCounter.dim x)
local notation "out" => bits x e v (h+1)
local notation "old" => bits x e v h

theorem append (w d : Word) (b : Bool) (lt : d.length < v.length)
    (ok : (v[d.length] && b) = b) :
    Call (write b) (-3) (state x e v o h w d) (2*d.length+3+(2*d.length+3)) true
      (-3) (state x e v o h w (d ++ [b])) := by
  have p := SATBankCursor.record x Z v d b lt
  rw [ok] at p
  have q := SATLayerWrite.call x w old d b (by rw [SATLayerCell.length]; exact lt)
  exact pass (SATLayerTape.live o _ p) (working o _ q)

theorem call (pos : 0 < x.players) (reach : SATBankLoop.Reachable x v)
    (atO : SATSite.At x o (SATWitnessPort.target x e).2)
    (w d : Word) (lt : d.length < v.length) (hit : (masks (dim x))[d.length]? = some w) :
    ∃ t ≤ SATLayerCell.cost B+6*v.length+9,
      Call machine (-3) (state x e v o h w d) t true (-3)
        (state x e v o h w (d ++ [(out)[d.length]'(by rw [SATLayerCell.length]; exact lt)])) := by
  have a := SATLayerTape.live o (atRow x w old d) (SATBankCursor.probe x Z v d lt)
  have live := List.getElem?_eq_getElem lt
  have le : d.length < (out).length := by rw [SATLayerCell.length]; exact lt
  cases b : v[d.length] <;> rw [b] at live a
  · have no : (out)[d.length]? = some false := SATScatter.no_revival _ _ _ live
    rw [List.getElem?_eq_getElem le,Option.some.injEq] at no
    rw [no]
    have z := append x e v o h w d false lt (by simp)
    exact ⟨_,by omega,PaintLink.call write (fail SATLayerCell.machine a) z⟩
  · obtain ⟨_,ht,p⟩ := SATLayerCell.call x e v o h pos reach atO w d hit live
    rw [List.getElem?_eq_getElem le,Option.getD_some] at p
    have z := append x e v o h w d (out)[d.length] lt (by rw [b,Bool.true_and])
    exact ⟨_,by omega,PaintLink.call write (pass a p) z⟩

end ATL.Complexity.SATLayerVisit
