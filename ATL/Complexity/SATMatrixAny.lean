import ATL.Complexity.SATMatrixChildren


/-! A temporary zero at a live slot indicates a witness. Rollback
reports whether this happened and clears the entire scratch track. -/
namespace ATL.Complexity.SATMatrixAny
open Encoding SATCanvas SATBankTape SATTableCounter SATChoices SATLive
open SATMatrixVisit SATMatrixTape SATChildView DecisionLink DecisionSeq

variable {m : Nat} (M : Machine m SATMatrixTape.width)
def invert := PaintLink.choose (fun b => stop SATMatrixTape.width (!b)) M
def machine := SATMatrixChildren.machine (invert M)

variable (r : Saved) (x : FormulaInput) (p v d : Word) (f : Word → Bool) (C : Nat)
local notation "s" => atRow x p v d
local notation "ws" => masks (dim x)

def Visitor := ∀ (u w : Word), (ws)[u.length]? = some w → v[u.length]? = some true →
  ∃ t ≤ C, Call M (-3) (framePair r s (atRow x w v u)) t (f w) (-3) (framePair r s (atRow x w v u))

theorem call (ok : Fits x v) (visit : Visitor M r x p v d f C) :
    ∃ t ≤ SATBankRound.budget (encodeFormula x).length v.length C,
      Call (machine M) (-3) (SATMatrixTape.board r (SATChildView.clean s)) t ((pick ws v).any f)
        (-3) (SATMatrixTape.board r (SATChildView.clean s)) := by
  have len : v.length = (ws).length := by rw [count]; exact ok
  have size : (SATChildAny.removeHits f v ws).length = v.length := by simp [SATChildAny.removeHits,len]
  have clear : SATBankVisit.Clears v (SATChildAny.removeHits f v ws) := by
    intro j h
    obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp h
    have le : j < (ws).length := by omega
    simp [SATChildAny.removeHits,List.getElem?_zipWith,h,List.getElem?_eq_getElem le]
  have test : SATMatrixVisit.Tests (invert M) r s x v (SATChildAny.removeHits f v ws) C := by
    intro u w _ hit live
    obtain ⟨t,le,path⟩ := visit u w hit live
    simp only [SATChildAny.removeHits,List.getElem?_zipWith,live,hit,Option.getD_some,Bool.true_and]
    exact ⟨t,le,PaintLink.call (fun b => stop SATMatrixTape.width (!b)) path (stopped ..)⟩
  rw [← SATChildAny.changed f v ws len,← SATChildView.blank]
  exact SATMatrixChildren.call _ r _ _ _ _ _ test clear size ok

end ATL.Complexity.SATMatrixAny
