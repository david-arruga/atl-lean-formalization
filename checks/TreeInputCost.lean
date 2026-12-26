import ATL.Satisfiability.TreeRequest

/-! Small exact comparisons. The two identical triples both have to
be charged, even when the first one matches. -/
namespace ATL.TreeAutomaton.Eval.Compare.Tests
open AlternatingTree

private def a : InputFormula 2 2 := .atom 0
private def b : InputFormula 2 2 := .atom 1
private def v := #v[true,false]
private def w := #v[true,true]
private def u := InputFormula.until v a b
private def src : Code 2 2 := (false,u)
private def dst : Code 2 2 := (true,b)
private def edge : Code 2 2 × Fin 1 × Code 2 2 := (src,0,dst)
private def table : Table (Code 2 2) 1 := [edge,edge]

#guard (mask #v[] #v[]).out
#guard (prefixBits v w 1 (by decide)).out
#guard (mask v w).probes == 2
#guard !(mask v w).out
#guard !(formula u (.until w a b)).out
#guard (formula u (.until w a b)).probes == 7
#guard (formula u (.always v a)).probes == 1
#guard !(formula (.neg a) (.neg b)).out
#guard !(formula (.next w a) (.next v a)).out
#guard (formula (.disj a b) (.disj a b)).probes == 5
#guard !(formula (.always v a) (.always v b)).out
#guard !(code src (true,u)).out
#guard (code src (true,u)).probes == 8
#guard (triple edge edge).probes == 12
#guard !(triple (src,(0 : Fin 2),dst) (src,1,dst)).out
#guard (findTriple table edge).out
#guard !(findTriple table (src,0,(false,b))).out
#guard (findTriple table edge).probes == 27
#guard (findCode [] src).probes == 1
#guard (findCode (signed u) dst).probes == 23
#guard (Prepare.nodes u).out == 3 && (Prepare.nodes u).probes == 5
#guard (descent dst src).out
#guard (descent src src).out
#guard !(descent (true,u) src).out

private def ask (t : Table (Code 2 2) 1) (x : Code 2 2) :=
  requestBill (k := 1) (signed u) src t 0 x

#guard (ask table dst).out
#guard (ask table dst).probes == 59
#guard !(ask [] dst).out
#guard (ask [(src,0,src)] src).out
#guard !(ask [(src,0,(true,u))] (true,u)).out
#guard !(ask [(src,0,(false,.neg a))] (false,.neg a)).out

end ATL.TreeAutomaton.Eval.Compare.Tests

open ATL ATL.AlternatingTree ATL.TreeAutomaton.Eval ATL.TreeAutomaton.Eval.Prepare

private def rep : InputFormula 1 4 := .disj (.atom 3) (.disj (.atom 1) (.atom 3))
#guard (atoms rep []).out == [3,1,3]
#guard (seek (3 : Fin 4) [3,1,3]).out == some 0
#guard (seek (2 : Fin 4) [3,1,3]).out == none
#guard (seek (2 : Fin 4) [3,1,3]).probes == 10
#guard (prepare rep).out.formula == (.disj (.atom 0) (.disj (.atom 1) (.atom 0)) : InputFormula 1 3)
#guard (prepare rep).out.nodes == 5
#guard (prepare rep).out.width == 3
#guard (sign rep).out == signed rep
#guard (sign rep).probes == 25
#guard (prepare rep).probes == 50
