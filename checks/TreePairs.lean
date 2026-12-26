import ATL.Satisfiability.TreeExecutable

/-! No directions, rejecting and accepting loops, successful leaves,
empty alphabets, and the explicit signed ATL transition test. -/
namespace ATL.AlternatingTree.SolverTests

def toy (d : Nat) (accept needs legal : Bool) : Data Unit Unit d where
  states := [()]
  alphabet := [()]
  start := ()
  good _ := accept
  test _ _ t := legal && (!needs || (List.finRange d).all fun i => t.contains ((),i,()))

#guard (toy 0 false true true).nonemptyB
#guard !(toy 0 true false false).nonemptyB
#guard !(toy 1 false true true).nonemptyB
#guard (toy 1 true true true).nonemptyB
#guard (toy 2 false false true).nonemptyB
#guard !(toy 2 false true true).nonemptyB
#guard !({toy 1 true false true with alphabet := []}).nonemptyB

/-- Two directions must share the same choice at a given address. -/
def mixed : Data Unit Bool 2 where
  states := [false,true]
  alphabet := [()]
  start := false
  good q := !q
  test q _ t := if q then t.contains (true,0,true) else
    t.contains (false,0,false) && t.contains (false,1,true)

#guard !mixed.nonemptyB

open TreeAutomaton.Eval

def atom : InputFormula 1 1 := .atom 0

#guard (data (k := 1) (by decide) atom).nonemptyB
#guard (data (k := 1) (by decide) atom).test (false,atom) (fun _ => true) []
#guard !(data (k := 1) (by decide) atom).test (true,atom) (fun _ => true) []

def full := Vector.replicate 1 true
def none := Vector.replicate 1 false
def one : Fin (2^1) → Bool := fun i => i.val == 1
#guard modalB (k := 2) (by decide) full false one
#guard !modalB (k := 2) (by decide) none false one
#guard !modalB (k := 2) (by decide) full true one
#guard modalB (k := 2) (by decide) none true one

#print axioms Machine.nonempty_iff
#print axioms Data.Represents.correct
#print axioms decideSAT_iff
end ATL.AlternatingTree.SolverTests
