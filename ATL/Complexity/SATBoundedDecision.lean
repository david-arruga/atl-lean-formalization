import ATL.Complexity.SATBoundedClock

/-! A single binary decision machine covers all common-coalition
instances up to a chosen slot ceiling without eventuality claims. -/
namespace ATL.Complexity.SATBoundedDecision
open Encoding SATChildView SATCommonVotes DecisionSeq TypeElimination Voting

def Fragment (limit : Nat) (x : FormulaInput) :=
  (slots x.tree).length ≤ limit ∧ Common x ∧
  ∀ e : Eventuality x.players x.atoms, e.claim ∉ closure x.tree

def test (limit : Nat) := follow (SATBoundedPairs.machine limit).2 (stop SATChildView.width true)
def machine (limit : Nat) := SATPairDecision.machine (test limit)

theorem decision (limit : Nat) (w : Word) (h : ∀ x, SATInput.parse w = some x → Fragment limit x) :
    ∃ k ≤ SATPruneMachine.time (SATBoundedPairs.clock limit) w.length, ∃ b,
      (machine limit).FirstHalt w k b ∧ (b = true ↔ SATInput.language w) := by
  apply SATPairDecision.onWord
  intro x hx
  obtain ⟨rfl,pos⟩ := (SATInput.parse_iff ..).mp hx
  obtain ⟨le,common,absent⟩ := h x hx
  exact SATCommonDecision.checks (SATBoundedPairs.machine limit).2 x _ absent
    (fun v => SATBoundedPairs.nextTest x pos v limit common le)

theorem exponential (limit : Nat) (w : Word)
    (h : ∀ x, SATInput.parse w = some x → Fragment limit x) :
    ∃ k ≤ 2^(7*(5*limit+70)*(w.length+2)^2), ∃ b,
      (machine limit).FirstHalt w k b ∧ (b = true ↔ SATInput.language w) := by
  obtain ⟨k,le,r⟩ := decision limit w h
  exact ⟨k,Nat.le_trans le (SATPruneBound.clock _ _ _ (SATBoundedClock.bound limit) _),r⟩

end ATL.Complexity.SATBoundedDecision
