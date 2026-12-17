import ATL.Complexity.SATRankPrefix

/-! A single machine finds the previous retained slot or the left
delimiter. The current address is excluded from the count. -/
namespace ATL.Complexity.SATRankPrevious
open Encoding SATCanvas SATLocalRead SATLocalSweep SATSlotRead SATSite SATRankOrder
open DecisionLink DecisionSeq RemainingMarks

def skip := SATQueryLogic.invert (SATQueryLogic.combine (· || ·) (enabled false) (enabled true))
def machine := DecisionCycle.loop prev skip.2
def price (b : Nat) := 2*(1+SATLocalRead.price b)+b+6
def budget (b : Nat) := (b+1)*price b

variable (x : FormulaInput) (a : Ink)
local notation "src" => SATIndex.result x
local notation "B" => List.length (encodeFormula x)
local notation "s" => home x a

theorem detect_both (j : Nat) (m : Mark x j) :
    SATQueryLogic.Tests skip j s (!(hit x j)) (2*(1+SATLocalRead.price B)) := by
  rw [Nat.two_mul]
  exact ((detect x a j false m).combine (· || ·) (detect x a j true m)).invert

def Post (i : Nat) (l : Int) (b : Bool) :=
  if b then ∃ j : Nat, l = j ∧ j < i ∧ hit x j = true ∧ rank x i = rank x j + 1
  else l = -3 ∧ rank x i = 0

theorem seek (i : Nat) (js : List Nat) (p : Pending src i js) (le : i ≤ B) :
    ∃ t ≤ (js.length+1)*price B, ∃ l b, Call machine i s t b l s ∧ Post x i l b := by
  induction js generalizing i with
  | nil =>
    refine ⟨_,?_,_,_,DecisionCycle.reject skip.2 (previous x a (RemainingMarks.done p)),rfl,?_⟩
    · simp only [List.length_nil,Nat.one_mul,Nat.zero_add]; unfold price; omega
    · exact SATRankPrefix.count x i [] p
  | cons j js ih =>
    obtain ⟨move,tail,lt⟩ := RemainingMarks.step p
    have m : Mark x j := (p.exactMarks j (by omega) (by omega)).mpr ⟨j,by simp,rfl⟩
    obtain ⟨_,ht,q⟩ := detect_both x a j m
    have e : rank x i = rank x j + (hit x j).toNat := by
      rw [SATRankPrefix.count x i _ p,SATRankPrefix.count x j _ tail,List.filter_cons]
      cases hit x j <;> simp
    rw [List.length_cons,Nat.succ_mul]
    cases h : hit x j <;> rw [h] at q e
    · obtain ⟨_,hu,l,b,r,post⟩ := ih j tail (by omega)
      refine ⟨_,?_,_,_,DecisionCycle.again (previous x a move) q r,?_⟩
      · unfold price at hu ⊢; omega
      · cases b
        · exact ⟨post.1,e.trans post.2⟩
        · obtain ⟨k,hk,low,yes,eq⟩ := post
          exact ⟨k,hk,by omega,yes,e.trans eq⟩
    · exact ⟨_,by unfold price; omega,_,_,DecisionCycle.done (previous x a move) q,
        j,rfl,lt,h,e⟩

theorem call (i : Nat) (le : i ≤ B) :
    ∃ t ≤ budget B, ∃ l b, Call machine i s t b l s ∧ Post x i l b := by
  obtain ⟨t,h,r⟩ := seek x a i _ (SATRankPrefix.pending x i le) le
  have n := SATMarks.size x
  have cap := nodes_le_payload x.tree (indexWidth x.atoms)
  refine ⟨t,Nat.le_trans h (Nat.mul_le_mul_right _ ?_),r⟩
  have := List.length_filter_le (fun j => decide (j < i)) (SATIndex.positions x).reverse
  rw [encodeFormula_length]; omega

end ATL.Complexity.SATRankPrevious
