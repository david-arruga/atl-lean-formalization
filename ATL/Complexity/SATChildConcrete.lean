import ATL.Complexity.SATChildQueries

/-! Concrete restoring scans and a constant-time shortcut for a live
parent when the closure contains no next request. -/
namespace ATL.Complexity.SATChildConcrete
open Encoding SATCanvas SATChildView SATBankTape SATTableCounter SATChoices SATLive
open SATChildQueries DecisionLink TypeElimination.Voting

variable (x : FormulaInput) (p v d : Word)
local notation "s" => SATChildView.clean (atRow x p v d)
local notation "B" => List.length (encodeFormula x)

theorem probe (u w : Word) (lt : u.length < v.length) :
    let a := pairTape (atRow x p v d) (atRow x w v u)
    Call (TrackProduct.lift view (SATBankCursor.machine none)) (-3) a
      (2*u.length+3) v[u.length] (-3) a :=
  TrackProduct.call view _ (SATBankCursor.probe x w v u lt)

theorem root_scan (ok : Fits x v) (hp : p.length = dim x) (f : Bool → Bool → Bool) :
    ∃ t ≤ SATBankRound.budget B v.length (2*(2*B+7)),
      Call (SATChildAny.machine (rootQuery f)) (-3) s t
        ((pick (masks (dim x)) v).any fun w => f (p.headD false) (w.headD false)) (-3) s := by
  apply SATChildAny.call _ _ _ _ _ _ _ ok
  intro u w hit _
  exact roots x v d p u w hp (SATChoices.width (List.mem_of_getElem? hit)) f

theorem trivial_next (empty : slots x.tree = []) (i : Fin (rows x v).length) :
    SATLiveChecks.next x v i = true := by
  apply (survivesNext_iff ..).mpr
  intro j
  have h : ¬ 0 < (slots x.tree).length := by simp [empty]
  rw [selectChild,dif_neg h]
  have lt := i.isLt
  generalize rows x v = rs at *
  cases rs <;> simp_all

theorem shortcut (empty : slots x.tree = []) :
    SATLiveChecks.NextTest x v (DecisionSeq.stop space true) 0 := by
  intro u w i _
  rw [trivial_next x v empty i]
  exact ⟨0,Nat.le_refl _,DecisionSeq.stopped ..⟩

end ATL.Complexity.SATChildConcrete
