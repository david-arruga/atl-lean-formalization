import ATL.Complexity.SATMatrixLayout

/-! Reuse the child sweep with the roles reversed. At the outer level
the reverse pass commits the next vector instead of rolling it back. -/
namespace ATL.Complexity.SATMatrixRound
open SATMatrixTape SATMatrixLayout Encoding SATCanvas SATChildView SATPairLayout SATBankRound SATBankTape
open SATLive SATTableCounter SATMaskTrace DecisionLink DecisionSeq TypeElimination

variable {m : Nat} (M : Machine m SATMatrixTape.width)
def adjust := relabel SATMatrixLayout.encode (relabel rotate M)
def machine := follow (SATMatrixChildren.sweep (adjust M))
  (work (TrackProduct.lift view SATBankCommit.machine))

def stage (x : FormulaInput) (v : Word) := SATMatrixTape.board SATMatrixLayout.zero (outer (ready x v))

variable (x : FormulaInput) (v d : Word) (C : Nat)

def Tests := ∀ (u w : Word), u.length < v.length →
  (SATChoices.masks (dim x))[u.length]? = some w → v[u.length]? = some true →
  let s := SATMatrixTape.clean (SATChildView.clean (atRow x w v u))
  ∃ t ≤ C, Call M (-3) s t (d[u.length]?.getD false) (-3) s

theorem call (test : Tests M x v d C) (clear : SATBankVisit.Clears v d)
    (len : d.length = v.length) (ok : Fits x v) :
    ∃ t ≤ budget (encodeFormula x).length v.length C,
      Call (machine M) (-3) (stage x v) t (v != d) (-3) (stage x d) := by
  have visit : SATMatrixVisit.Tests (adjust M) SATMatrixLayout.zero empty x v d C := by
    intro u w lt hit live
    obtain ⟨t,le,p⟩ := test u w lt hit live
    have q := SATPairLayout.call SATMatrixLayout.encode SATMatrixLayout.inverse (SATPairLayout.call rotate SATMatrixLayout.twice p)
    rw [SATMatrixLayout.row] at q
    exact ⟨t,le,q⟩
  obtain ⟨t,le,p⟩ := SATMatrixChildren.run _ SATMatrixLayout.zero empty x v d C visit clear len (SATMaskTrace.full (dim x)) 0 rfl
    (by rw [SATChoices.count,Nat.zero_add]; exact Eq.symm ok)
  rw [SATChoices.count,← (show v.length = _ from ok)] at le
  rw [List.take_zero,atRow,SATSnapshot.empty] at p
  have q := working SATMatrixLayout.zero (TrackProduct.call view empty (SATBankCommit.call x (SATMaskTrace.zero (dim x)) v d len))
  exact ⟨_,by unfold budget; omega,pass p q⟩

def RowTest := ∀ (u w : Word) (i : Fin (rows x v).length), SATLiveChecks.Current x v u w i →
  let s := SATMatrixTape.clean (SATChildView.clean (atRow x w v u))
  ∃ t ≤ C, Call M (-3) s t (passes x.tree (rows x v) i) (-3) s

theorem round (h : RowTest M x v C) (ok : Fits x v) :
    ∃ t ≤ budget (encodeFormula x).length v.length C,
      Call (machine M) (-3) (stage x v) t (v != step x v)
        (-3) (stage x (step x v)) := by
  apply call M x v _ C _ (dead x v) (SATScatter.length ..) ok
  intro u w _ e live
  obtain ⟨i,hi,_,p⟩ := SATLiveIndex.index x v live e
  rw [p,Option.getD_some]
  exact h u w i ⟨live,e,hi⟩

end ATL.Complexity.SATMatrixRound
