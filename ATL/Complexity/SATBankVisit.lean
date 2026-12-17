import ATL.Complexity.SATBankCommit
import ATL.Complexity.SATIteration

/-! A row test runs only on a live mask. It must restore the cursor,
the mask, the old vector and the prefix already written. -/
namespace ATL.Complexity.SATBankVisit
open Encoding SATCanvas SATBankTape SATBankCursor SATChoices SATTableCounter
open DecisionLink DecisionSeq

variable {m : Nat} (M : Machine m space)
def visit := PaintLink.choose (fun b => machine (some b)) (follow (machine none) M)

variable (x : FormulaInput) (v d : Word) (C : Nat)

def Tests := ∀ (u : Word) (w : Word), u.length < v.length →
  (masks (dim x))[u.length]? = some w → v[u.length]? = some true →
  ∃ t ≤ C, Call M (-3) (atRow x w v u) t (d[u.length]?.getD false) (-3) (atRow x w v u)

def Clears := ∀ j : Nat, v[j]? = some false → d[j]? = some false

theorem call (test : Tests M x v d C) (clear : Clears v d) (len : d.length = v.length)
    (u w : Word) (lt : u.length < v.length) (atMask : (masks (dim x))[u.length]? = some w) :
    ∃ t ≤ C+4*v.length+6, Call (visit M) (-3) (atRow x w v u) t true (-3)
      (atRow x w v (u ++ [d[u.length]'(by omega)])) := by
  have a := probe x w v u lt
  have live := List.getElem?_eq_getElem lt
  have le : u.length < d.length := by omega
  cases b : v[u.length] <;> rw [b] at live a
  · have no := clear _ live
    rw [List.getElem?_eq_getElem le,Option.some.injEq] at no
    have r := record x w v u false lt
    rw [b,Bool.false_and] at r
    rw [no]
    exact ⟨_,by omega,PaintLink.call (fun y => machine (some y)) (fail M a) r⟩
  · obtain ⟨_,ht,p⟩ := test u w lt atMask live
    rw [List.getElem?_eq_getElem le,Option.getD_some] at p
    have r := record x w v u d[u.length] lt
    rw [b,Bool.true_and] at r
    exact ⟨_,by omega,PaintLink.call (fun y => machine (some y)) (pass a p) r⟩

end ATL.Complexity.SATBankVisit
