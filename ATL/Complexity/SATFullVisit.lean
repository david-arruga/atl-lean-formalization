import ATL.Complexity.SATFullRow

/-! Run the full row predicate at live slots and write a false bit
at every dead slot, preserving the original bank until commit. -/
namespace ATL.Complexity.SATFullVisit
open Encoding SATCanvas SATLive SATBankTape
open SATLayerResult (W)
open SATLayerInterface (clean)
open DecisionLink DecisionSeq TypeElimination Voting
open SATFullView (lift)
open SATChoices SATTableCounter

def write (b : Bool) := lift (SATBankCursor.machine (some b))
def visit := PaintLink.choose write (follow (lift (SATBankCursor.machine none)) SATFullRow.machine)

variable (x : FormulaInput) (v : Word)
local notation "B" => List.length (encodeFormula x)

theorem call (pos : 0 < x.players) (reach : SATBankLoop.Reachable x v)
    (u w : Word) (lt : u.length < v.length) (hit : (masks (dim x))[u.length]? = some w) :
    ∃ t ≤ SATFullRow.cost B+4*v.length+6, Call visit (-3) (clean (atRow x w v u)) t true (-3)
      (clean (atRow x w v (u ++ [(step x v)[u.length]'(by rw [step,SATScatter.length]; exact lt)]))) := by
  have a := SATFullView.call (SATBankCursor.probe x w v u lt)
  have live := List.getElem?_eq_getElem lt
  have le : u.length < (step x v).length := by rw [step,SATScatter.length]; exact lt
  cases b : v[u.length] <;> rw [b] at live a
  · have no := SATLive.dead x v _ live
    rw [List.getElem?_eq_getElem le,Option.some.injEq] at no
    have r := SATBankCursor.record x w v u false lt
    rw [b,Bool.false_and] at r
    rw [no]
    exact ⟨_,by omega,PaintLink.call write (fail SATFullRow.machine a) (SATFullView.call r)⟩
  · obtain ⟨i,hi,_,ans⟩ := SATLiveIndex.index x v live hit
    obtain ⟨_,ht,p⟩ := SATFullRow.call x v w u i pos reach ⟨live,hit,hi⟩
    rw [List.getElem?_eq_getElem le,Option.some.injEq] at ans
    have r := SATBankCursor.record x w v u (step x v)[u.length] lt
    rw [b,Bool.true_and,ans] at r
    rw [ans]
    exact ⟨_,by omega,PaintLink.call write (pass a p) (SATFullView.call r)⟩

end ATL.Complexity.SATFullVisit
