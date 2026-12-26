import ATL.Satisfiability.HintikkaTight

/-! Distinguish the raw and prepared procedures, the missing grand
test, and the empty-support boundary of tight satisfiability. -/
namespace ATL.Hintikka.Tableau.PreparedTests
open Form Prepare

theorem separation (q : Bool) :
    ∃ (R : Orders Minimality.seed q) (T : Orders (input q Minimality.seed) q)
      (l r : List (Event 1 Bool)),
      R.Agenda l ∧ T.Agenda r ∧ ¬ R.IsOpen l ∧ T.IsOpen r := by
  obtain ⟨R⟩ := orders_exist Minimality.seed q
  obtain ⟨T⟩ := orders_exist (input q Minimality.seed) q
  obtain ⟨l,a,_⟩ := R.agenda_exists
  obtain ⟨r,b,_⟩ := T.agenda_exists
  exact ⟨R,T,l,r,a,b,Prepare.separation q R T a r⟩

theorem grand_test (O : Orders Grand.theta false) :
    ∃ l, O.Agenda l ∧ Grand.e ∈ l ∧ ¬ O.IsOpen l ∧
      ∀ r, Grand.e ∉ r → O.IsOpen r := by
  obtain ⟨l,h,_⟩ := O.agenda_exists
  exact ⟨l,h,Classical.byContradiction fun k => Grand.rejected O h (Grand.skipped O k),
    Grand.rejected O h,fun _ => Grand.skipped O⟩

theorem grand_tight (i : Fin 1) : (core Grand.theta).support i := by
  simp [Grand.theta,Grand.empty,Grand.body,Grand.g,Grand.all,conj,core,Formula.imp,Formula.support]

def plain : InputFormula 1 1 := .atom 0

theorem empty_support : ¬ plain.decode.TightSatisfiable := by
  rw [← plain.checkTight_correct]
  decide

def nested : Board.F 1 Bool := «until» Grand.all Grand.a (always Grand.all Grand.a)
example : pivots nested = [Grand.g,Grand.a] := rfl
example : (compact false nested).length ≤ 14 * size nested + 13 := compact_length _ _

#print axioms separation
#print axioms grand_test
#print axioms grand_tight
#print axioms empty_support
#print axioms Prepare.correct
#print axioms Prepare.linear_exponent
#print axioms Prepare.agreement
end ATL.Hintikka.Tableau.PreparedTests
