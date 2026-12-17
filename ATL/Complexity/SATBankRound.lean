import ATL.Complexity.SATBankVisit

/-! Synchronize one mask increment with one output bit. A complete
sweep commits all decisions together and returns a change flag. -/
namespace ATL.Complexity.SATBankRound
open Encoding SATCanvas SATBankTape SATBankVisit SATChoices SATTableCounter
open SATMaskTrace SATTypeBits DecisionLink DecisionSeq DecisionCycle

variable {m : Nat} (M : Machine m space)
def sweep := loop (visit M) SATSparseCarry.machine
def machine := follow (sweep M) SATBankCommit.machine
def price (b r c : Nat) := c+4*r+2*b+15
def budget (b r c : Nat) := r*price b r c + (2*r+3)

variable (x : FormulaInput) (v d : Word) (C : Nat)
local notation "B" => List.length (encodeFormula x)

theorem run (test : Tests M x v d C) (clear : Clears v d) (len : d.length = v.length)
    {w z : Word} {ws : List Word} (h : Trace w ws true z)
    (j : Nat) (suffix : (masks (dim x)).drop j = ws) (cap : j+ws.length = v.length) :
    ∃ t, t+1 ≤ ws.length*price B v.length C ∧
      Call (sweep M) (-3) (atRow x w v (d.take j)) t true (-3) (atRow x z v d) := by
  have one (k : Nat) (u : Word) (lt : k < v.length)
      (hit : (masks (dim x))[k]? = some u) :
      ∃ t ≤ C+4*v.length+6, Call (visit M) (-3) (atRow x u v (d.take k)) t true
        (-3) (atRow x u v (d.take (k+1))) := by
    have e : (d.take k).length = k := by simp [Nat.min_eq_left (by omega : k ≤ d.length)]
    obtain ⟨_,le,p⟩ := SATBankVisit.call M x v d C test clear len (d.take k) u
      (by omega) (by rw [e]; exact hit)
    rw [List.take_succ_eq_append_getElem (by omega : k < d.length)]
    simpa only [e] using (show ∃ t ≤ C+4*v.length+6, Call (visit M) (-3)
      (atRow x u v (d.take k)) t true (-3)
      (atRow x u v (d.take k ++ [d[(d.take k).length]'(by omega)])) from ⟨_,le,p⟩)
  generalize eq : true = c at h
  induction h generalizing j with
  | @last w c u e | @more w z ws c u e _ ih =>
    have hit : (masks (dim x))[j]? = some w := by rw [← List.head?_drop,suffix]; rfl
    have hw := width (List.mem_of_getElem? hit)
    simp only [List.length_cons,List.length_nil] at cap
    obtain ⟨_,le,p⟩ := one j w (by omega) hit
    have q := SATTableCounter.call x w (SATSnapshot.bank v (d.take (j+1))) hw
    rw [e] at q
    first
    | rw [← eq] at q
      rw [← eq]
      rw [List.take_of_length_le (by omega : d.length ≤ j+1)] at p q
      refine ⟨_,?_,DecisionCycle.done p q⟩
      simp only [List.length_cons,List.length_nil]; unfold price; omega
    | have tail := congrArg List.tail suffix
      rw [List.tail_drop,List.tail_cons] at tail
      obtain ⟨_,ht,r⟩ := ih (j+1) tail (by omega) eq
      refine ⟨_,?_,again p q r⟩
      rw [List.length_cons,Nat.succ_mul ws.length]
      unfold price at ht ⊢
      omega

def ready (x : FormulaInput) (v : Word) := tape x (zero (dim x)) v

theorem call (test : Tests M x v d C) (clear : Clears v d) (len : d.length = v.length)
    (fits : SATLive.Fits x v) :
    ∃ t ≤ budget B v.length C,
      Call (machine M) (-3) (ready x v) t (v != d) (-3) (ready x d) := by
  obtain ⟨t,le,p⟩ := run M x v d C test clear len (full (dim x)) 0 rfl
    (by rw [count,Nat.zero_add]; exact Eq.symm fits)
  rw [count,← (show v.length = _ from fits)] at le
  rw [List.take_zero,atRow,SATSnapshot.empty] at p
  have q := SATBankCommit.call x (zero (dim x)) v d len
  exact ⟨_,by unfold budget; omega,pass p q⟩

end ATL.Complexity.SATBankRound
