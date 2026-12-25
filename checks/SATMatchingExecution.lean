import ATL.Complexity.SATMatchingExecution

/-! SAT-029. Concrete checks with shared pending requests, a strict
deletion followed by stabilization, and valid and invalid encodings. -/
namespace ATL.Complexity.SATMatching.Tests
open ATL.Encoding ATL.TypeElimination
private def a : InputFormula 1 1 := .atom 0
private def x := InputFormula.next #v[true] a
private def t := InputFormula.until #v[true] a a.neg
private def rows : Rows 1 1 := [[a,t,.next #v[true] t], [a,t,.next #v[true] t], [t,a.neg]]

/-- Three requests for one eventuality. A single table costs 14 tests,
with three more per row for next. The first round is stationary. -/
theorem shared :
    (cache t rows).map (fun c => c.2.2) = [14] ∧
    rows.map (fun v => (MatchingCost.next t rows v).2) = [3,3,3] ∧
    execute t 3 rows = (rows,23) := by decide +kernel

/-- Five calls before deletion, then three on the fixed family. -/
theorem stopping :
    execute x 0 [[x],[]] = ([[x],[]],0) ∧
    execute x 1 [[x],[]] = ([[]],5) ∧
    execute x 2 [[x],[]] = ([[]],8) ∧
    execute x 3 [[x],[]] = ([[]],8) := by decide

/-- Zero-width signatures and malformed inputs perform no matches. -/
theorem inputs :
    run [] = (false,0) ∧ run (encodeFormula ⟨0,1,.atom 0⟩) = (false,0) ∧
    run (encodeFormula ⟨1,1,a⟩) = (true,0) ∧
    run (encodeFormula ⟨1,1,.neg (.disj a a.neg)⟩) = (false,0) := by decide

/-- info: ((true, 18), true, 28) -/
#guard_msgs in
#eval (run (encodeFormula ⟨1,1,x⟩), run (encodeFormula ⟨1,1,t⟩))

#print axioms shared
#print axioms stopping
#print axioms inputs
end ATL.Complexity.SATMatching.Tests
