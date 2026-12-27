import ATL.Complexity.FlatTogether

namespace ATL.Complexity.FlatSAT.Tests
open Encoding ATSClauses

def single : Vector Bool 2 := #v[true,false]
def a : Tree 2 1 := .atom 0
def node := InputFormula.next single a
def two := InputFormula.disj node node

example (r : Word) : checked 2 1 (putTree two r) :=
  (checked_eq ..).mpr ⟨trivial,trivial⟩

example (r : Word) : ¬checked 2 1 (putTree (.next single node) r) :=
  fun h => (checked_eq ..).mp h

example : grand 2 1 (tree two) (tree node) := by
  intro i h
  rw [tree,named_eq] at h
  rw [tree,node,member_eq]
  simp [two,node,a,InputFormula.decode,Formula.support] at h
  exact h

example : ¬ named 2 1 (tree two) 1 := by
  rw [tree,named_eq]
  simp [two,node,a,InputFormula.decode,Formula.support,InputFormula.members,single]

example : ¬ elect 2 [] (tree node) := by
  intro e
  have t := e 0 (by rw [tree,node,member_eq]; rfl)
  exact (by decide : (0 : Nat) ≠ (tree node).length) t

-- Repeated subtrees retain distinct addresses.
#guard (putTree node (tree node)).length > (tree node).length
#guard (windows two []).length == 5
#guard (body 2 (putTree node [true])) == putTree a [true]
#guard ballot [true,false,true,true,false] (0 : Fin 1) == 2

end ATL.Complexity.FlatSAT.Tests
