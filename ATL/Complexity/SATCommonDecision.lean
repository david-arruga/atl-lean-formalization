import ATL.Complexity.SATCommonClock

/-! A family of binary machines indexed by a fixed positive number
of slots. A successful parse must satisfy the fragment hypothesis. -/
namespace ATL.Complexity.SATCommonDecision
open Encoding SATLive SATChildView SATCommonVotes TypeElimination Voting DecisionSeq

def Fragment (m : Nat) (x : FormulaInput) :=
  (slots x.tree).length = m ∧ Common x ∧
  ∀ e : Eventuality x.players x.atoms, e.claim ∉ closure x.tree

def test (m : Nat) := follow (SATCommonNext.machine m).2 (stop SATChildView.width true)
def machine (m : Nat) := SATPairDecision.machine (test m)

theorem checks {n : Nat} (M : Machine n SATChildView.width) (x : FormulaInput) (C : Nat)
    (absent : ∀ e : Eventuality x.players x.atoms, e.claim ∉ closure x.tree)
    (one : ∀ v, SATBankLoop.Reachable x v → SATPairChecks.NextTest M x v C) :
    SATPairLoop.Checks x (follow M (stop SATChildView.width true)) C := by
  intro v reach
  have witness : SATPairChecks.WitnessTest (stop SATChildView.width true) x v 0 := by
    intro u w i _ _
    refine ⟨0,Nat.le_refl _,true,stopped ..,iff_of_true rfl ?_⟩
    intro e mem
    have t := (SATBankLoop.invariant x reach).2.subset
      (List.getElem_mem (l := rows x v) i.isLt)
    exact (absent e ((isType_of_mem t).subset _ mem)).elim
  exact SATPairChecks.combine M (stop SATChildView.width true) x v (one v reach) witness

theorem decision (m : Nat) (w : Word) (h : ∀ x, SATInput.parse w = some x → Fragment m x) :
    ∃ k ≤ SATPruneMachine.time (SATCommonNext.cost m) w.length, ∃ b,
      (machine m).FirstHalt w k b ∧ (b = true ↔ SATInput.language w) := by
  apply SATPairDecision.onWord
  intro x hx
  obtain ⟨rfl,pos⟩ := (SATInput.parse_iff ..).mp hx
  obtain ⟨size,common,absent⟩ := h x hx
  exact checks (SATCommonNext.machine m).2 x _ absent
    (SATCommonNext.call m x pos size common)

theorem exponential (m : Nat) (w : Word) (h : ∀ x, SATInput.parse w = some x → Fragment m x) :
    ∃ k ≤ 2^(7*(3*m+47+20)*(w.length+2)^(1+1)), ∃ b,
      (machine m).FirstHalt w k b ∧ (b = true ↔ SATInput.language w) := by
  obtain ⟨k,le,r⟩ := decision m w h
  exact ⟨k,Nat.le_trans le (SATPruneBound.clock _ _ _ (SATCommonClock.clock m) _),r⟩

end ATL.Complexity.SATCommonDecision
