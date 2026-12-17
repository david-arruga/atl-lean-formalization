import ATL.Complexity.SATChildSweep

/-! A temporary zero at a live slot indicates a witness. Rollback
reports whether this happened and clears the entire scratch track. -/
namespace ATL.Complexity.SATChildAny
open Encoding SATCanvas SATBankTape SATTableCounter SATChoices SATLive
open SATChildView DecisionLink DecisionSeq

def removeHits (f : Word → Bool) (v : Word) (ws : List Word) :=
  v.zipWith (fun b w => b && !(f w)) ws

theorem changed (f : Word → Bool) (v : Word) (ws : List Word) (len : v.length = ws.length) :
    (v != removeHits f v ws) = (pick ws v).any f := by
  induction v generalizing ws with
  | nil => simp [removeHits,pick]
  | cons b v ih =>
    cases ws with
    | nil => simp at len
    | cons w ws =>
      simp only [List.length_cons,Nat.succ.injEq] at len
      have eq := ih ws len
      unfold removeHits at *
      cases b <;> simp [pick,← eq] <;> grind

variable {m : Nat} (M : Machine m SATChildView.width)
def invert := PaintLink.choose (fun b => stop SATChildView.width (!b)) M
def machine := SATChildSweep.machine (invert M)

variable (x : FormulaInput) (p v d : Word) (f : Word → Bool) (C : Nat)
local notation "s" => atRow x p v d
local notation "ws" => masks (dim x)

def Visitor := ∀ (u w : Word), (ws)[u.length]? = some w → v[u.length]? = some true →
  ∃ t ≤ C, Call M (-3) (pairTape s (atRow x w v u)) t (f w) (-3) (pairTape s (atRow x w v u))

theorem call (ok : Fits x v) (visit : Visitor M x p v d f C) :
    ∃ t ≤ SATBankRound.budget (encodeFormula x).length v.length C,
      Call (machine M) (-3) (SATChildView.clean s) t ((pick ws v).any f)
        (-3) (SATChildView.clean s) := by
  have len : v.length = (ws).length := by rw [count]; exact ok
  have size : (removeHits f v ws).length = v.length := by simp [removeHits,len]
  have clear : SATBankVisit.Clears v (removeHits f v ws) := by
    intro j h
    obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp h
    have le : j < (ws).length := by omega
    simp [removeHits,List.getElem?_zipWith,h,List.getElem?_eq_getElem le]
  have test : SATChildVisit.Tests (invert M) s x v (removeHits f v ws) C := by
    intro u w _ hit live
    obtain ⟨t,le,path⟩ := visit u w hit live
    simp only [removeHits,List.getElem?_zipWith,live,hit,Option.getD_some,Bool.true_and]
    exact ⟨t,le,PaintLink.call (fun b => stop SATChildView.width (!b)) path (stopped ..)⟩
  rw [← changed f v ws len,← SATChildView.blank]
  exact SATChildSweep.call _ _ _ _ _ _ test clear size ok

end ATL.Complexity.SATChildAny
