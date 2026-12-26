import ATL.Satisfiability.TreeTime

namespace ATL.TreeAutomaton.Eval.Run.Tests
open AlternatingTree

def single : InputFormula 1 4 := .atom 3
def empty : InputFormula 0 4 := .atom 3
def sameAtom : InputFormula 2 4 := .disj (.atom 3) (.atom 3)

#guard (alphabet (ids sameAtom).length).out.length == 4
#guard (Prepare.prepare sameAtom).out.formula ==
  (.disj (.atom 0) (.atom 0) : InputFormula 2 2)
#guard (power 2 0).out == 1
#guard (menu 1 1).out == 21
#guard (build 1 (projected single)).out.fuel == 9
#guard (build 1 (projected single)).out.acts.length == 32
#guard (build 1 (projected single)).out.dom.length == 9
#guard (build 1 (projected single)).out.dirs == [0]
#guard (build 1 (projected single)).out.states == signed (projected single)
#guard (run (k := 1) (by decide) (projected single)).out
#guard (clock empty).out == search empty
#guard (clock empty).out
#guard (clock empty).probes ≤ total 0 1 1

#print axioms Run.nonempty_time
#print axioms Run.clock_measured

end ATL.TreeAutomaton.Eval.Run.Tests
