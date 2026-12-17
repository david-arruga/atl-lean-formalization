import ATL.Complexity.SATMatrixMatch


/-! The parent remains visible to the test. Only the child track
advances. A false answer on a live child records a hit. -/
namespace ATL.Complexity.SATMatrixVisit
open SATMatrixTape SATChildView
open Encoding SATCanvas SATBankTape SATBankCursor SATChoices SATTableCounter
open DecisionLink DecisionSeq

variable {m : Nat} (M : Machine m SATMatrixTape.width)
def framePair (r : Saved) (p q : Tape space) := SATMatrixTape.board r (pairTape p q)

def visit := PaintLink.choose (fun b => work (TrackProduct.lift view (machine (some b)))) (follow (work (TrackProduct.lift view (machine none))) M)

variable (r : Saved) (p : Tape space) (x : FormulaInput) (v d : Word) (C : Nat)

def Tests := ∀ (u : Word) (w : Word), u.length < v.length →
  (masks (dim x))[u.length]? = some w → v[u.length]? = some true →
  ∃ t ≤ C, Call M (-3) (framePair r p (atRow x w v u)) t (d[u.length]?.getD false) (-3) (framePair r p (atRow x w v u))

theorem call (test : Tests M r p x v d C) (clear : SATBankVisit.Clears v d) (len : d.length = v.length)
    (u w : Word) (lt : u.length < v.length) (atMask : (masks (dim x))[u.length]? = some w) :
    ∃ t ≤ C+4*v.length+6, Call (visit M) (-3) (framePair r p (atRow x w v u)) t true (-3)
      (framePair r p (atRow x w v (u ++ [d[u.length]'(by omega)]))) := by
  have a := working r (TrackProduct.call view p (probe x w v u lt))
  have live := List.getElem?_eq_getElem lt
  have le : u.length < d.length := by omega
  cases b : v[u.length] <;> rw [b] at live a
  · have no := clear _ live
    rw [List.getElem?_eq_getElem le,Option.some.injEq] at no
    have r := working r (TrackProduct.call view p (record x w v u false lt))
    rw [b,Bool.false_and] at r
    rw [no]
    exact ⟨_,by omega,PaintLink.call (fun y => work (TrackProduct.lift view (machine (some y)))) (fail M a) r⟩
  · obtain ⟨_,ht,path⟩ := test u w lt atMask live
    rw [List.getElem?_eq_getElem le,Option.getD_some] at path
    have r := working r (TrackProduct.call view p (record x w v u d[u.length] lt))
    rw [b,Bool.true_and] at r
    exact ⟨_,by omega,PaintLink.call (fun y => work (TrackProduct.lift view (machine (some y)))) (pass a path) r⟩

end ATL.Complexity.SATMatrixVisit
