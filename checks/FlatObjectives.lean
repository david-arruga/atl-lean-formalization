import ATL.Complexity.FlatFullForward
namespace ATL.Complexity.FlatSAT.Tests
open Encoding ATSClauses Temporal

def bitA : Tree 1 1 := .atom 0
def ownerA : Vector Bool 1 := #v[true]

example : InSigma3P language ∧ ∀ L, InSigma3P L → HardWriter.Reduces L language := complete

example : ¬ language (encodeFormula ⟨1,1,bitA⟩) := by
  rw [onInput]
  rintro ⟨_,n,σ,h,e,_,A,_⟩
  exact e ⟨⟨0,A.players_pos⟩,fun _ a => (False.elim a)⟩

example : ¬ language (encodeFormula ⟨1,1,.always ownerA bitA⟩) := by
  rw [onInput]
  exact fun h => h.1

example : flat false (.always ownerA bitA) := ⟨rfl,trivial⟩
example : ¬flat true (.always ownerA bitA) := fun h => Bool.false_ne_true h.1.symm
example : pairKind true (.disj bitA bitA) = .release := rfl
example : pairKind false (.disj bitA bitA) = .reach := rfl

-- Inclusive right endpoint of Release, exclusive left guard of until.
example : ¬watch .release (· = 2) (· < 2) := by
  rw [release_iff]
  exact fun h => Nat.lt_irrefl _ (h 2 (fun j l => Nat.ne_of_lt l))

example : watch .reach (· < 2) (· = 2) := ⟨2,rfl,fun _ l => l⟩

#guard row 2 [true,false,false,true] 1 == [false,true]
#guard clip 3 19 == 2

end ATL.Complexity.FlatSAT.Tests
