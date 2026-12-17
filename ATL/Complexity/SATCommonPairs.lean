import ATL.Complexity.SATCommonVotes

/-! Each ordered pair may use a different live witness. -/
namespace ATL.Complexity.SATCommonPairs
open Encoding SATSlotCoverage SATCommonVotes SATSlotRule TypeElimination.Voting

variable (x : FormulaInput) (P : SATSlotRule.Row x) (rs : List (SATSlotRule.Row x))

def holds (Q : SATSlotRule.Row x) (i j : Index x) :=
  let a := (slots x.tree)[i.val]
  let b := (slots x.tree)[j.val]
  decide ((InputFormula.next a.1 a.2 ∈ P → a.2 ∈ Q) ∧
    (InputFormula.neg (.next b.1 b.2) ∈ P → opposite b.2 ∈ Q))

def tested (i j : Index x) := rs.any fun Q => holds x P Q i j

theorem weaken (z : RootProfile x.tree) (Q : SATSlotRule.Row x) (i j : Index x)
    (a : ∀ k, low x z k → i = k) (b : ∀ k, high x z k → j = k)
    (e : holds x P Q i j = true) : Matches x.tree P Q z := by
  simp only [holds,decide_eq_true_eq] at e
  constructor
  · intro k m t
    subst_vars
    have eq := a k t
    subst k
    exact e.1 m
  · intro k m t
    have eq := b k t
    subst k
    exact e.2 m

theorem extract (z : RootProfile x.tree) (Q : SATSlotRule.Row x) (i j : Index x)
    (a : low x z i) (b : high x z j) (e : Matches x.tree P Q z) :
    holds x P Q i j = true :=
  decide_eq_true ⟨fun m => e.positive i m a,fun m => e.negative j m b⟩

theorem exact_pair (h : Common x) (z : RootProfile x.tree) (i j : Index x)
    (a : low x z i) (b : high x z j) :
    (chooseSuccessor x.tree P z rs).isSome = tested x P rs i j := by
  rw [chooseSuccessor,List.isSome_find?,tested]
  congr 1
  funext Q
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  exact ⟨extract x P z Q i j a b,weaken x P z Q i j
    (fun k => low_unique x h z i k a) (fun k => high_unique x h z j k b)⟩

theorem all_pairs (h : Common x) :
    survivesNext x.tree P rs = true ↔ ∀ i j, tested x P rs i j = true := by
  rw [survivesNext_iff]
  constructor
  · intro all i j
    obtain ⟨d,a,b⟩ := realize x h i j
    have e := all d
    rw [selectChild,dif_pos h.nonzero,exact_pair x P rs h _ i j a b] at e
    exact e
  · intro pairs d
    rw [selectChild,dif_pos h.nonzero,chooseSuccessor,List.isSome_find?,List.any_eq_true]
    obtain ⟨i,j,a,b⟩ := dominate x h (signedVotes (ownerOf x.tree) h.nonzero d)
    obtain ⟨Q,m,t⟩ := List.any_eq_true.mp (pairs i j)
    exact ⟨Q,m,decide_eq_true (weaken x P _ Q i j a b t)⟩

end ATL.Complexity.SATCommonPairs
