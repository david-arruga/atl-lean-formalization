import ATL.Complexity.SATPairLayout

/-! Reuse the child sweep with the roles reversed. At the outer level
the reverse pass commits the next vector instead of rolling it back. -/
namespace ATL.Complexity.SATPairRound
open Encoding SATCanvas SATChildView SATPairLayout SATBankRound SATBankTape
open SATLive SATTableCounter SATMaskTrace DecisionLink DecisionSeq TypeElimination

variable {m : Nat} (M : Machine m SATChildView.width)
def machine := follow (SATChildSweep.sweep (relabel transpose M))
  (TrackProduct.lift view SATBankCommit.machine)

variable (x : FormulaInput) (v d : Word) (C : Nat)

def Tests := ∀ (u w : Word), u.length < v.length →
  (SATChoices.masks (dim x))[u.length]? = some w → v[u.length]? = some true →
  let s := SATChildView.clean (atRow x w v u)
  ∃ t ≤ C, Call M (-3) s t (d[u.length]?.getD false) (-3) s

theorem call (test : Tests M x v d C) (clear : SATBankVisit.Clears v d)
    (len : d.length = v.length) (ok : Fits x v) :
    ∃ t ≤ budget (encodeFormula x).length v.length C,
      Call (machine M) (-3) (outer (ready x v)) t (v != d) (-3) (outer (ready x d)) := by
  have visit : SATChildVisit.Tests (relabel transpose M) empty x v d C := by
    intro u w lt hit live
    obtain ⟨t,le,p⟩ := test u w lt hit live
    have q := SATPairLayout.call transpose twice p
    rw [orient] at q
    exact ⟨t,le,q⟩
  obtain ⟨t,le,p⟩ := SATChildSweep.run _ empty x v d C visit clear len (full (dim x)) 0 rfl
    (by rw [SATChoices.count,Nat.zero_add]; exact Eq.symm ok)
  rw [SATChoices.count,← (show v.length = _ from ok)] at le
  rw [List.take_zero,atRow,SATSnapshot.empty] at p
  have q := TrackProduct.call view empty (SATBankCommit.call x (zero (dim x)) v d len)
  exact ⟨_,by unfold budget; omega,pass p q⟩

def RowTest := ∀ (u w : Word) (i : Fin (rows x v).length), SATLiveChecks.Current x v u w i →
  let s := SATChildView.clean (atRow x w v u)
  ∃ t ≤ C, Call M (-3) s t (passes x.tree (rows x v) i) (-3) s

theorem round (h : RowTest M x v C) (ok : Fits x v) :
    ∃ t ≤ budget (encodeFormula x).length v.length C,
      Call (machine M) (-3) (outer (ready x v)) t (v != step x v)
        (-3) (outer (ready x (step x v))) := by
  apply call M x v _ C _ (dead x v) (SATScatter.length ..) ok
  intro u w _ e live
  obtain ⟨i,hi,_,p⟩ := SATLiveIndex.index x v live e
  rw [p,Option.getD_some]
  exact h u w i ⟨live,e,hi⟩

end ATL.Complexity.SATPairRound
