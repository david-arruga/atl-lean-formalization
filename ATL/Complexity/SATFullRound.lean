import ATL.Complexity.SATFullVisit

/-! Synchronize the full row visit with the existing subset counter.
The final reverse pass commits all decisions together. -/
namespace ATL.Complexity.SATFullRound
open Encoding SATCanvas SATLive SATBankTape
open SATLayerResult (W)
open SATLayerInterface (clean)
open DecisionLink DecisionSeq TypeElimination Voting
open SATChoices SATTableCounter SATMaskTrace DecisionCycle
open SATBankRound (price budget ready)
open SATFullView (lift)
open SATFullVisit (visit)

def sweep := loop visit (lift SATSparseCarry.machine)
def machine := follow sweep (lift SATBankCommit.machine)

variable (x : FormulaInput) (v : Word)
local notation "B" => List.length (encodeFormula x)
local notation "C" => SATFullRow.cost B
local notation "d" => SATLive.step x v

theorem run (pos : 0 < x.players) (reach : SATBankLoop.Reachable x v)
    {w z : Word} {ws : List Word} {c : Bool} (h : Trace w ws c z) (eq : true = c)
    (j : Nat) (suffix : (masks (dim x)).drop j = ws) (cap : j+ws.length = v.length) :
    ∃ t, t+1 ≤ ws.length*price B v.length C ∧
      Call sweep (-3) (clean (atRow x w v ((d).take j))) t true (-3) (clean (atRow x z v d)) := by
  have len : (d).length = v.length := SATScatter.length ..
  have one (k : Nat) (u : Word) (lt : k < v.length)
      (hit : (masks (dim x))[k]? = some u) :
      ∃ t ≤ C+4*v.length+6, Call visit (-3) (clean (atRow x u v ((d).take k))) t true
        (-3) (clean (atRow x u v ((d).take (k+1)))) := by
    have e : ((d).take k).length = k := by simp [Nat.min_eq_left (by omega : k ≤ (d).length)]
    have p := SATFullVisit.call x v pos reach ((d).take k) u (by omega) (by rw [e]; exact hit)
    rw [List.take_succ_eq_append_getElem (by omega : k < (d).length)]
    simpa only [e] using p
  induction h generalizing j with
  | @last w c u e | @more w z ws c u e _ ih =>
    have hit : (masks (dim x))[j]? = some w := by rw [← List.head?_drop,suffix]; rfl
    have hw := width (List.mem_of_getElem? hit)
    simp only [List.length_cons,List.length_nil] at cap
    obtain ⟨_,le,p⟩ := one j w (by omega) hit
    have q := SATFullView.call (SATTableCounter.call x w (SATSnapshot.bank v ((d).take (j+1))) hw)
    rw [e] at q
    first
    | rw [← eq] at q
      rw [List.take_of_length_le (by omega : (d).length ≤ j+1)] at p q
      refine ⟨_,?_,DecisionCycle.done p q⟩
      simp only [List.length_cons,List.length_nil]; unfold price; omega
    | have tail := congrArg List.tail suffix
      rw [List.tail_drop,List.tail_cons] at tail
      obtain ⟨_,ht,r⟩ := ih eq (j+1) tail (by omega)
      refine ⟨_,?_,again p q r⟩
      rw [List.length_cons,Nat.succ_mul ws.length]
      unfold price at ht ⊢
      omega

theorem call (pos : 0 < x.players) (reach : SATBankLoop.Reachable x v) :
    ∃ t ≤ budget B v.length C,
      Call machine (-3) (clean (ready x v)) t (v != d) (-3) (clean (ready x d)) := by
  have fits := (SATBankLoop.invariant x reach).1
  obtain ⟨t,le,p⟩ := run x v pos reach (full (dim x)) rfl 0 rfl
    (by rw [count,Nat.zero_add]; exact Eq.symm fits)
  rw [count,← (show v.length = _ from fits)] at le
  rw [List.take_zero,atRow,SATSnapshot.empty] at p
  have q := SATFullView.call (SATBankCommit.call x (zero (dim x)) v d (SATScatter.length ..))
  have len : (d).length = v.length := SATScatter.length ..
  exact ⟨_,by unfold budget; omega,pass p q⟩

end ATL.Complexity.SATFullRound
