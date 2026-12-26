import ATL.Complexity.ATSBatchDecision

/-! Two rows with different query charges. The second row repeats
a membership. A separate invalid example has only empty proposals.
The two constant answer streams exercise both validator branches. -/
namespace ATL.Complexity.ATSBatch.Tests
open Encoding ATSOracle ATSService

private def small : Listed.Row 1 1 2 :=
  ⟨#v[false],fun _ => [[0]],fun _ => by decide⟩

private def large : Listed.Row 1 1 2 :=
  ⟨#v[true],fun _ => [[1],[0,0]],fun _ => by decide⟩

private def emptyRow : Listed.Row 1 1 2 :=
  ⟨#v[false],fun _ => [[]],fun _ => by decide⟩

private def table (rows : Fin 2 → Listed.Row 1 1 2) : Source where
  players := ⟨1,by decide⟩
  atoms := ⟨1,by decide⟩
  states := ⟨2,by decide⟩
  start := 0
  rows := rows
  formula := .until #v[true] (.atom 0) (.next #v[true] (.atom 0))

private def good := table (fun s => if s.val = 0 then small else large)
private def bad := table (fun _ => emptyRow)
private def yes : Oracle := fun _ => true
private def no : Oracle := fun _ => false

#guard good.menuEntries == 3
#guard good.memberships == 4
#guard bad.memberships == 0
#guard units good (0 : Fin 2) == 16
#guard units good (1 : Fin 2) == 25
#guard allowance good == row good (0 : Fin 2) + row good (1 : Fin 2)
#guard allowance good < 2 * row good (1 : Fin 2)
#guard (ATSService.history no good).map (fun e => e.state.val) == [0,1,0,1,0,1]
#guard (ATSService.history yes good).map (fun e => e.state.val) == [0,1,0,1,0,1]
#guard invoice good (service no good) ≤ 3 * allowance good
#guard invoice good (service yes good) ≤ 3 * allowance good
#guard bits no good ≤ 3 * allowance good
#guard (ATSCheck.queries no good).length == 8
#guard (ATSCheck.queries yes bad).length == 2
#guard (ATSCheck.queries no bad).length == 8
#guard evaluation yes bad == 0
#guard evaluation no bad > 0
#guard (ATSDecision.queries no []).isEmpty

example : Funded good := funded good (good.valid_iff.mp (by decide))
example : ¬ Funded bad := by unfold Funded; decide

example (a : Oracle) :
    total good (service a good) ≤ 256*(size good+1)^4 :=
  ATSBatch.total_bound good a (good.valid_iff.mp (by decide))

example (a : Oracle) :
    total bad (service a bad) ≤ (96*indexWidth (2*size bad+1)+280)*(size bad+1)^4 :=
  total_log bad a

example (w : Word) : ATSDecision.work ATSSAT.solve w ≤ 768*(w.length+1)^4 :=
  decision_work ATSSAT.solve ATSSAT.solve_iff w

example (a : Oracle) (w : Word) :
    ATSDecision.work a w ≤ (96*indexWidth (2*w.length+1)+792)*(w.length+1)^4 :=
  decision_log a w

end ATL.Complexity.ATSBatch.Tests
