import ATL.Complexity.SATDirectionRule

/-! Read the claim and the stopping condition on the original
parent mask. Escape checks the complement of the invariant. -/
namespace ATL.Complexity.SATDirectionLabels
open Encoding SATLocalRead SATWitnessPort SATSite SATQueryLogic SATIntervals
open SATLive SATCanvas TypeElimination Voting

def claim (y : Bool) := if y then here .plain else here .negative
def goal (y : Bool) := if y then visit true else invert (visit false)

variable (x : FormulaInput) (e : Eventuality x.players x.atoms)
  (v p d : Word) (i : Fin (rows x v).length) (a : Ink)
local notation "B" => List.length (encodeFormula x)
local notation "w" => SATMembership.ink x p a
local notation "R" => (rows x v)[i.val]

theorem member (cur : SATLiveChecks.Current x v d p i) (f : InputFormula x.players x.atoms) :
    has x w (payload f) = decide (f ∈ R) := by
  apply Bool.eq_iff_iff.mpr
  rw [has,SATRowScan.member,SATMembership.selected a p
    (SATChoices.width (List.mem_of_getElem? cur.mask)),decide_eq_true_eq]
  exact (SATLiveIndex.member x v cur.live cur.mask cur.index f).symm

theorem call (pos : 0 < x.players) (cur : SATLiveChecks.Current x v d p i)
    (typed : IsType x.tree (· ∈ R)) (o : Nat) (atO : At x o (target x e).2) :
    Tests (claim (sign x e)) o (home x w) (decide (e.claim ∈ R)) (price B) ∧
    Tests (goal (sign x e)) o (home x w) (decide (e.goal ∈ R)) (price B) := by
  have inside := SATDirectionRule.inside x e atO
  obtain ⟨suffix,bits⟩ := atO.2
  cases e with
  | reach c f g =>
    obtain ⟨gap,_,rh⟩ := SATSibling.pair (o := .until c) (f := f) (g := g)
      (r := suffix) atO.1 bits
    rw [← member x v p d i a cur,Eventuality.goal,← member x v p d i a cur g]
    exact ⟨query w pos atO .plain (by simp [target,payload,putTree,SATVirtual.kinds]),SATLocalRead.child w pos atO.1 gap true rh⟩
  | escape c f =>
    obtain ⟨gap,t⟩ := SATSite.child (o := .always c) (f := f) (r := suffix) atO.1 bits
    have mem : f ∈ closure x.tree := closure_closed x.tree _ inside _ (by simp [target,obligations])
    have eq : decide (opposite f ∈ R) = !(has x w (payload f)) := by
      rw [member x v p d i a cur]
      apply Bool.eq_iff_iff.mpr
      simp [opposite_label typed mem]
    rw [← member x v p d i a cur,Eventuality.goal,eq]
    exact ⟨query w pos atO .negative (by simp [target,payload,putTree,SATVirtual.kinds]),
      (SATLocalRead.child w pos atO.1 gap false t).invert⟩

end ATL.Complexity.SATDirectionLabels
