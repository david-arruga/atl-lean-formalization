import ATL.Complexity.SATMatrixClock

/-! No slot ceiling. The same binary machine handles every positive
slot count under the common-coalition and no-eventuality hypotheses. -/
namespace ATL.Complexity.SATUniformCommon
open Encoding SATLive SATCommonVotes SATMatrixNext TypeElimination Voting

def Fragment (x : FormulaInput) :=
  Common x ∧ ∀ e : Eventuality x.players x.atoms, e.claim ∉ closure x.tree

def machine := SATMatrixDecision.machine SATMatrixNext.machine.2

theorem checks (x : FormulaInput) (pos : 0 < x.players) (h : Fragment x) :
    SATMatrixLoop.Checks x SATMatrixNext.machine.2 (cost (encodeFormula x).length) := by
  intro v reach u w i cur
  have t := (SATBankLoop.invariant x reach).2.subset
    (List.getElem_mem (l := rows x v) i.isLt)
  have no (e : Eventuality x.players x.atoms) (mem : e.claim ∈ (rows x v)[i.val]) : False :=
    h.2 e ((isType_of_mem t).subset _ mem)
  have eq : passes x.tree (rows x v) i = SATLiveChecks.next x v i := by
    apply Bool.eq_iff_iff.mpr
    rw [passes_iff]
    exact ⟨fun a => a.1,fun a => ⟨a,fun e mem => (no e mem).elim⟩⟩
  rw [eq]
  exact SATMatrixNext.call x pos h.1 v w u reach i cur

theorem decision (w : Word) (h : ∀ x, SATInput.parse w = some x → Fragment x) :
    ∃ k ≤ SATPruneMachine.time cost w.length, ∃ b,
      machine.FirstHalt w k b ∧ (b = true ↔ SATInput.language w) := by
  apply SATMatrixDecision.onWord
  intro x hx
  obtain ⟨rfl,pos⟩ := (SATInput.parse_iff ..).mp hx
  exact checks x pos (h x hx)

theorem exponential (w : Word) (h : ∀ x, SATInput.parse w = some x → Fragment x) :
    ∃ k ≤ 2^(336*(w.length+2)^2), ∃ b,
      machine.FirstHalt w k b ∧ (b = true ↔ SATInput.language w) := by
  obtain ⟨k,le,r⟩ := decision w h
  exact ⟨k,Nat.le_trans le (SATPruneBound.clock _ _ _ SATMatrixClock.bound _),r⟩

end ATL.Complexity.SATUniformCommon
