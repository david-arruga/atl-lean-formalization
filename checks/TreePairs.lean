import ATL.Satisfiability.TreeCharges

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

#guard (toy 1 true true true).measured.out
#guard !(toy 1 false true true).measured.out
-- The accepting state cannot be due. Two valid cells cost 2 and 3 probes per choice.
#guard (toy 1 true true true).measured.probes == 120
-- The rejecting variant also visits the waiting singleton.
#guard (toy 1 false true true).measured.probes == 192
#guard (bits 3).length == 8
#guard (Cell.codes [true,false]).length == 9
#guard (choices [true,false] [()] 2).length == 256
#guard (matrix (k := 2) (by decide) full false one).probes == 4
#guard (rowBill (k := 2) (by decide) (fun _ => true) (fun _ _ => true) false (.always full atom)).probes == 6

#guard (toy 1 true true true).administrative.out
#guard !(toy 1 false true true).administrative.out
#guard (Data.lookup [⟨[true,false],[]⟩] ⟨[false,true,false],[]⟩).out
#guard !(Data.lookup [⟨[true,false],[]⟩] ⟨[false,true],[false]⟩).out
#guard (Data.lookup [⟨[true,false],[]⟩] ⟨[false,true,false],[]⟩).probes == 12

#print axioms charged_correct
#print axioms Data.direction_spec
#print axioms Data.administrative_spec
#print axioms fixed_player_probes
#print axioms active_bound
#print axioms search_iff
#print axioms Machine.nonempty_iff
#print axioms Data.Represents.correct
#print axioms decideSAT_iff
end ATL.AlternatingTree.SolverTests
