import ATL.Complexity.SATRankPrevious

/-! A fixed threshold is a finite-control parameter. Stop early when
the delimiter is encountered. The final probe distinguishes equality
from having more predecessors. -/
namespace ATL.Complexity.SATRankCompare
open Encoding SATCanvas SATLocalRead SATRankOrder DecisionLink DecisionSeq
open SATQueryTape SATQueryLogic

def prior : Proc := ⟨_,SATRankPrevious.machine⟩
def test (exactly : Bool) : Nat → Proc
  | 0 => if exactly then invert prior else const true
  | k+1 => seq prior (test exactly k)

def answer (exactly : Bool) (k r : Nat) :=
  if exactly then decide (k = r) else decide (k ≤ r)

variable (x : FormulaInput) (a : Ink)
local notation "B" => List.length (encodeFormula x)
local notation "s" => home x a

theorem call (exactly : Bool) (k i : Nat) (le : i ≤ B) :
    ∃ t ≤ (k+1)*SATRankPrevious.budget B, ∃ l : Int, -3 ≤ l ∧ l ≤ i ∧
      Call (test exactly k).2 i s t (answer exactly k (rank x i)) l s := by
  induction k generalizing i with
  | zero =>
    rw [test,Nat.one_mul]
    cases exactly with
    | false => exact ⟨0,by omega,i,by omega,by omega,by simpa [answer,const] using stopped i s true⟩
    | true =>
      obtain ⟨t,ht,l,b,p,h⟩ := SATRankPrevious.call x a i le
      have u := BooleanLink.call (fun y _ => !y) p (stopped l s true)
      cases b
      · obtain ⟨rfl,z⟩ := h
        rw [z]
        exact ⟨t,ht,-3,by omega,by omega,u⟩
      · obtain ⟨j,rfl,lt,_,eq⟩ := h
        rw [eq,show answer true 0 (rank x j+1) = false by simp [answer]]
        exact ⟨t,ht,j,by omega,by omega,u⟩
  | succ k ih =>
    obtain ⟨_,ht,l,b,p,h⟩ := SATRankPrevious.call x a i le
    rw [test,Nat.succ_mul]
    cases b
    · obtain ⟨rfl,z⟩ := h
      rw [z,show answer exactly (k+1) 0 = false by cases exactly <;> simp [answer]]
      exact ⟨_,by omega,-3,by omega,by omega,fail (test exactly k).2 p⟩
    · obtain ⟨j,rfl,lt,_,eq⟩ := h
      obtain ⟨_,hu,y,lo,hi,q⟩ := ih j (by omega)
      rw [eq,show answer exactly (k+1) (rank x j+1) = answer exactly k (rank x j) by
        cases exactly <;> simp [answer]]
      exact ⟨_,by omega,y,lo,by omega,pass p q⟩

end ATL.Complexity.SATRankCompare
