import ATL.Complexity.SATLayerVisit

/-! Synchronize the subset counter with both processed prefixes.
Only the witness workspace needs a changing formula mask. -/
namespace ATL.Complexity.SATLayerSweep
open Encoding SATLayerTape SATBankTape SATLive SATTableCounter SATChoices
open DecisionLink DecisionSeq TypeElimination.Voting
open SATLayerCell (bits state)
open SATMaskTrace DecisionCycle

def machine := loop SATLayerVisit.machine (layer SATSparseCarry.machine)
def price (n r : Nat) := SATLayerCell.cost n+6*r+2*n+18

variable (x : FormulaInput) (e : Eventuality x.players x.atoms) (v : Word) (o h : Nat)
local notation "B" => List.length (encodeFormula x)
local notation "Z" => SATMaskTrace.zero (SATTableCounter.dim x)
local notation "out" => bits x e v (h+1)
local notation "old" => bits x e v h

theorem one (pos : 0 < x.players) (reach : SATBankLoop.Reachable x v)
    (atO : SATSite.At x o (SATWitnessPort.target x e).2)
    (k : Nat) (w : Word) (lt : k < v.length) (hit : (masks (dim x))[k]? = some w) :
    ∃ t ≤ SATLayerCell.cost B+6*v.length+9,
      Call SATLayerVisit.machine (-3) (state x e v o h w ((out).take k)) t true
        (-3) (state x e v o h w ((out).take (k+1))) := by
  have le : k < (out).length := by rw [SATLayerCell.length]; exact lt
  have eq : ((out).take k).length = k := by simp [Nat.min_eq_left (Nat.le_of_lt le)]
  have p := SATLayerVisit.call x e v o h pos reach atO w ((out).take k)
    (by omega) (by rw [eq]; exact hit)
  rw [List.take_succ_eq_append_getElem le]
  simpa only [eq] using p

theorem carry (w d : Word) (hw : w.length = dim x) :
    Call (layer SATSparseCarry.machine) (-3) (state x e v o h w d) (2*B+7)
      (!(SATMaskCounter.bump w).1) (-3) (state x e v o h (SATMaskCounter.bump w).2 d) :=
  working o (atRow x Z v d) (SATTableCounter.call x w (SATSnapshot.bank old d) hw)

theorem run (pos : 0 < x.players) (reach : SATBankLoop.Reachable x v)
    (atO : SATSite.At x o (SATWitnessPort.target x e).2)
    {w z : Word} {ws : List Word} {c : Bool} (tr : Trace w ws c z) (eq : true = c)
    (j : Nat) (suffix : (masks (dim x)).drop j = ws) (cap : j+ws.length = v.length) :
    ∃ t, t+1 ≤ ws.length*price B v.length ∧
      Call machine (-3) (state x e v o h w ((out).take j)) t true (-3)
        (state x e v o h z out) := by
  have len := SATLayerCell.length x e v (h+1)
  induction tr generalizing j with
  | @last w c u f | @more w z ws c u f _ ih =>
    have hit : (masks (dim x))[j]? = some w := by rw [← List.head?_drop,suffix]; rfl
    have hw := SATChoices.width (List.mem_of_getElem? hit)
    simp only [List.length_cons,List.length_nil] at cap
    obtain ⟨_,le,p⟩ := one x e v o h pos reach atO j w (by omega) hit
    have q := carry x e v o h w ((out).take (j+1)) hw
    rw [f] at q
    first
    | rw [← eq] at q
      rw [List.take_of_length_le (by omega : (out).length ≤ j+1)] at p q
      refine ⟨_,?_,DecisionCycle.done p q⟩
      simp only [List.length_cons,List.length_nil]; unfold price; omega
    | have tail := congrArg List.tail suffix
      rw [List.tail_drop,List.tail_cons] at tail
      obtain ⟨_,ht,r⟩ := ih eq (j+1) tail (by omega)
      refine ⟨_,?_,again p q r⟩
      rw [List.length_cons,Nat.succ_mul ws.length]
      unfold price at ht ⊢
      omega

end ATL.Complexity.SATLayerSweep
