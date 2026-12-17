import ATL.Complexity.SATSingleNext

/-! Binary-input decision on the one-slot fragment without eventuality
claims. The machine is uniform. The restriction is a theorem hypothesis. -/
namespace ATL.Complexity.SATSingleDecision
open Encoding SATLive SATChildView TypeElimination Voting DecisionSeq

def Fragment (x : FormulaInput) :=
  (slots x.tree).length = 1 ∧ ∀ e : Eventuality x.players x.atoms, e.claim ∉ closure x.tree

def test := follow SATSingleNext.machine (stop SATChildView.width true)
def machine := SATPairDecision.machine test

variable {m : Nat} (M : Machine m SATChildView.width)

theorem checks (x : FormulaInput) (C : Nat) (h : Fragment x)
    (one : ∀ v, SATBankLoop.Reachable x v → SATPairChecks.NextTest M x v C) :
    SATPairLoop.Checks x (follow M (stop SATChildView.width true)) C := by
  intro v reach
  have witness : SATPairChecks.WitnessTest (stop SATChildView.width true) x v 0 := by
    intro u w i _ _
    refine ⟨0,Nat.le_refl _,true,stopped ..,iff_of_true rfl ?_⟩
    intro e mem
    have t := (SATBankLoop.invariant x reach).2.subset
      (List.getElem_mem (l := rows x v) i.isLt)
    exact (h.2 e ((isType_of_mem t).subset _ mem)).elim
  exact SATPairChecks.combine M (stop SATChildView.width true) x v
    (one v reach) witness

theorem decision (w : Word) (h : ∀ x, SATInput.parse w = some x → Fragment x) :
    ∃ k ≤ SATPruneMachine.time SATSingleNext.budget w.length, ∃ b,
      machine.FirstHalt w k b ∧ (b = true ↔ SATInput.language w) := by
  apply SATPairDecision.onWord
  intro x hx
  obtain ⟨rfl,pos⟩ := (SATInput.parse_iff ..).mp hx
  exact checks SATSingleNext.machine x (SATSingleNext.budget (encodeFormula x).length) (h x hx) (fun v reach => SATSingleNext.call x v pos reach (h x hx).1)

theorem exponential (w : Word) (h : ∀ x, SATInput.parse w = some x → Fragment x) :
    ∃ k ≤ 2^(7*(21+20)*(w.length+2)^(1+1)), ∃ b,
      machine.FirstHalt w k b ∧ (b = true ↔ SATInput.language w) := by
  obtain ⟨k,le,r⟩ := decision w h
  refine ⟨k,Nat.le_trans le (SATPruneBound.clock SATSingleNext.budget 21 1 ?_ _),r⟩
  intro b
  exact Nat.le_trans (SATSingleNext.clock b) (Nat.pow_le_pow_right (by decide) (by rw [Nat.pow_one]; omega))

end ATL.Complexity.SATSingleDecision
