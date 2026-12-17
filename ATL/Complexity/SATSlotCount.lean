import ATL.Complexity.SATCommonCheckClock

/-! Test whether the number of retained slots is k+1. A successful
search leaves the head at the last slot, whose rank must equal k. -/
namespace ATL.Complexity.SATSlotCount
open Encoding SATCanvas SATSlotLogic SATChildView SATQueryTape SATLocalRead
open DecisionLink DecisionSeq TypeElimination.Voting

def machine (k : Nat) : Test := ⟨_,BooleanLink.machine (fun y _ => y)
  (follow SATLastSlot.seek (SATRankGuard.machine true k).2) SATRankReturn.rewind⟩
def clock (n k : Nat) := SATLastSlot.cost n+SATRankGuard.budget n k+n+4

variable (x : FormulaInput) (a b : Ink) (k : Nat)
local notation "B" => List.length (encodeFormula x)
local notation "m" => List.length (slots x.tree)
local notation "s" => SATRegisterTape.tape x a b SATPins.empty

theorem call : Runs (machine k) (-3) s (decide (m = k+1)) (clock B k) := by
  by_cases h : 0 < m
  · obtain ⟨_,ht,i,g,addr,p⟩ := SATLastSlot.found x a b SATPins.empty h
    obtain ⟨_,hu,q⟩ := SATRankGuard.index x a b i g addr.enabled _ addr.key k
    have e : decide (k = (SATLastSlot.last x h).val) = decide (m = k+1) := by
      apply Bool.eq_iff_iff.mpr
      rw [decide_eq_true_eq,decide_eq_true_eq]
      unfold SATLastSlot.last; simp only; omega
    rw [e] at q
    have hi := addr.inside
    have back := SATChildQueries.parent (home x b) (SATLocalSweep.restore x a i (by omega) (by omega))
    exact ⟨_,by unfold clock; omega,BooleanLink.call (fun y _ => y) (pass p q) back⟩
  · obtain ⟨_,ht,l,y,p,post⟩ := SATLastSlot.search x a b SATPins.empty
    have total := SATRankIndex.total x
    cases y
    · obtain ⟨rfl,_⟩ := post
      have := SATRegisterAddress.capacity x
      have back := SATChildQueries.parent (home x b)
        (SATLocalSweep.restore x a (-3) (by omega) (by omega))
      rw [decide_eq_false (by omega : ¬ m = k+1)]
      exact ⟨_,by unfold clock; omega,BooleanLink.call (fun y _ => y)
        (fail (SATRankGuard.machine true k).2 p) back⟩
    · obtain ⟨_,_,_,_,e⟩ := post
      omega

theorem row (w v d : Word) :
    Runs (machine k) (-3) (clean (SATBankTape.atRow x w v d)) (decide (m = k+1)) (clock B k) := by
  rw [← SATChildView.blank x w v d]
  have r := call x (paint (SATReadRows.output x) (-2) (B+2) w (SATSnapshot.bank v d))
    (paint (SATReadRows.output x) (-2) (B+2) (SATMaskTrace.zero (SATTableCounter.dim x))
      (SATTypeBits.bits v)) k
  rw [SATRegisterTape.tape,SATLocalRead.home,SATQueryTape.clean,SATQueryTape.clean] at r
  exact r

end ATL.Complexity.SATSlotCount
