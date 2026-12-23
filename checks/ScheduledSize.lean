import ATL.Satisfiability.ScheduledSize

namespace ATL.Checks.ScheduledSize
open ATL.TypeElimination ATL.TypeElimination.ScheduledModel

def atom : InputFormula 1 1 := .atom 0

example : agenda atom = [] := by decide
example : rejects atom = false := by decide
example : stateCount atom ≤ 4 * atom.decode.nodeCount * 2 ^ (8 * atom.decode.nodeCount) :=
  stateCount_bound atom (by decide) (by decide)

end ATL.Checks.ScheduledSize
