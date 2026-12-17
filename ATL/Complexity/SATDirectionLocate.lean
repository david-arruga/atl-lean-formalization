import ATL.Complexity.SATDirectionCompare

/-! Reverse traversal terminates at the unique retained copy.
The rank decreases strictly after every failed comparison. -/
namespace ATL.Complexity.SATDirectionLocate
open Encoding SATCanvas SATSlotSite SATSlotCoverage SATRegisterTape SATRegisterAddress
open SATDirectionCompare SATRankOrder DecisionLink DecisionSeq

def search := DecisionCycle.loop previous test
def price (n : Nat) := SATRankPrevious.budget n + SATDirectionCompare.cost n + 2
def cost (n : Nat) := (n+1)*price n

variable (x : FormulaInput) (a b : Ink) (i : Nat) (j : Index x)
local notation "B" => List.length (encodeFormula x)
local notation "s" => tape x a b (pin i)

theorem run (pos : 0 < x.players) (valid : SATQueryCell.Valid x ⟨i,.step⟩)
    (key : word x i true = request x j) (n k : Nat) (le : k ≤ B)
    (eq : rank x k = n) (lt : j.val < rank x k) :
    ∃ t ≤ (n+1)*price B, ∃ l g, Address x j l g ∧ Call search k s t true l s := by
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
    obtain ⟨_,ht,z,y,p,post⟩ := SATRankPrevious.call x a k le
    cases y
    · have h := post.2
      omega
    obtain ⟨l,rfl,low,hitL,r⟩ := post
    have act : ∃ g, active x l g = true := by
      rcases Bool.or_eq_true_iff.mp hitL with h|h
      · exact ⟨false,h⟩
      · exact ⟨true,h⟩
    obtain ⟨g,hg⟩ := act
    obtain ⟨u,hu⟩ := present x l g hg
    have idx := SATRankIndex.index x l g hg u hu
    obtain ⟨_,hq,q⟩ := SATDirectionCompare.check x a b i l pos valid g hg
    have move := SATChildQueries.parent (SATQueryTape.stack x b (pin i)) p
    rw [key,hu] at q
    rw [Nat.succ_mul (n+1)]
    by_cases same : j = u
    · subst u
      rw [beq_self_eq_true,Bool.not_true] at q
      exact ⟨_,by unfold price; omega,l,g,⟨by omega,hg,hu⟩,DecisionCycle.done move q⟩
    have diff : request x j ≠ request x u := fun h => same (SATSlotCoverage.unique x j u h)
    have ne : j.val ≠ u.val := fun h => same (Fin.ext h)
    rw [beq_eq_false_iff_ne.mpr diff,Bool.not_false] at q
    obtain ⟨_,hv,l',g',addr,path⟩ := ih l (by omega) (by omega) (by omega)
    exact ⟨_,by unfold price at hv ⊢; omega,l',g',addr,DecisionCycle.again move q path⟩

end ATL.Complexity.SATDirectionLocate
