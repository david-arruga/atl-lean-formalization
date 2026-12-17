import ATL.Complexity.SATRankGuard

/-! When all slots have the same nonempty proper coalition, at most
one positive and one negative guard fire. Every pair is realizable. -/
namespace ATL.Complexity.SATCommonVotes
open Encoding SATSlotCoverage SATSlotRule TypeElimination.Voting

variable (x : FormulaInput)
structure Common : Prop where
  nonzero : 0 < (slots x.tree).length
  same : ∀ i j, ownerOf x.tree i = ownerOf x.tree j
  member : ∀ i, ∃ a : Fin x.players, (ownerOf x.tree i)[a.val] = true
  outside : ∀ i, ∃ a : Fin x.players, (ownerOf x.tree i)[a.val] = false

def low (z : RootProfile x.tree) (i : Index x) :=
  ∀ a : Fin x.players, (ownerOf x.tree i)[a.val] = true → z a = .inl i
def high (z : RootProfile x.tree) := negativeMatch (ownerOf x.tree) z

variable (h : Common x)
include h

theorem low_unique (z : RootProfile x.tree) (i j : Index x)
    (a : low x z i) (b : low x z j) : i = j := by
  obtain ⟨k,hk⟩ := h.member i
  exact Sum.inl.inj ((a k hk).symm.trans (b k (by rw [h.same j i]; exact hk)))

theorem high_unique (z : RootProfile x.tree) (i j : Index x)
    (a : high x z i) (b : high x z j) : i = j := by
  have ref (k : Index x) (t : high x z k) :
      refutation (ownerOf x.tree) z (ownerOf x.tree k) = some k := by
    rcases t with all|hit
    · obtain ⟨u,e⟩ := h.outside k
      exact (Bool.noConfusion ((all u).symm.trans e))
    · exact hit
  have e := ref i a
  rw [h.same i j,ref j b] at e
  exact (Option.some.inj e).symm

theorem realize (i j : Index x) :
    ∃ d : RootDigits x.tree, let z := signedVotes (ownerOf x.tree) h.nonzero d
                            low x z i ∧ high x z j := by
  obtain ⟨d,r,n⟩ := blocking_reply (ownerOf x.tree) h.nonzero j
    (fun _ _ => ⟨i.val,by have := i.isLt; omega⟩)
  refine ⟨d,?_,n⟩
  intro a ha
  have mem : InputFormula.members (ownerOf x.tree j) a := by
    rw [h.same j i]; exact ha
  exact positive_digit _ _ _ _ _ (congrArg Fin.val (r a mem))

theorem dominate (z : RootProfile x.tree) :
    ∃ i j : Index x, (∀ k, low x z k → i = k) ∧ (∀ k, high x z k → j = k) := by
  have choose (p : Index x → Prop) (u : ∀ i j, p i → p j → i = j) :
      ∃ i, ∀ k, p k → i = k := by
    by_cases e : ∃ k, p k
    · obtain ⟨i,a⟩ := e
      exact ⟨i,fun k => u i k a⟩
    · exact ⟨⟨0,h.nonzero⟩,fun k hk => (e ⟨k,hk⟩).elim⟩
  obtain ⟨i,a⟩ := choose _ (low_unique x h z)
  obtain ⟨j,b⟩ := choose _ (high_unique x h z)
  exact ⟨i,j,a,b⟩

end ATL.Complexity.SATCommonVotes
