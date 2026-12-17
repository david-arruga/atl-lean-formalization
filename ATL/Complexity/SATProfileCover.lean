import ATL.Complexity.SATProfileClock

/-! Any abstract signed profile has a legal digit profile preserving
all of its positive and negative requirements. A refutation fixes
the low voters. Its outsiders can choose a collective reply. -/
namespace ATL.Complexity.SATProfileCover
open TypeElimination.Voting
variable {n m : Nat} (o : Fin m → Vector Bool n) (v : Profile n m)

def Covers (z : Profile n m) :=
  (∀ a i, v a = .inl i → z a = .inl i) ∧
  (∀ i, negativeMatch o v i → negativeMatch o z i)

def digit (a : Fin n) : Fin (m+m+1) :=
  match v a with
  | .inl i => ⟨i.val,by omega⟩
  | .inr _ => ⟨0,by omega⟩

theorem keep (hm : 0 < m) (d : Digits n m) (a : Fin n) (i : Fin m)
    (vote : v a = .inl i) (eq : d a = digit v a) :
    signedVotes o hm d a = .inl i := by
  apply positive_digit
  rw [eq,digit,vote]

theorem unique (i j : Fin m) (hi : refutation o v (o i) = some i)
    (hj : refutation o v (o j) = some j) : i = j := by
  rw [unique_coalition hi hj] at hi
  exact Option.some.inj (hi.symm.trans hj)

theorem legal (hm : 0 < m) : ∃ d : Digits n m, Covers o v (signedVotes o hm d) := by
  by_cases h : ∃ i, refutation o v (o i) = some i
  · obtain ⟨i,hit⟩ := h
    obtain ⟨d,fixed,reply⟩ := blocking_reply o hm i (fun a _ => digit v a)
    refine ⟨d,?_,?_⟩
    · intro a j e
      have inside : (o i)[a.val] = true := by
        rw [← mask_of_refutation hit]
        simp [lowMask,e]
      exact keep o v hm d a j e (fixed a inside)
    · intro j neg
      rcases neg with grand|target
      · exact Or.inl grand
      · exact unique o v i j hit target ▸ reply
  · refine ⟨digit v,fun a i e => keep o v hm _ a i e rfl,?_⟩
    intro i neg
    rcases neg with grand|target
    · exact Or.inl grand
    · exact (h ⟨i,target⟩).elim

end ATL.Complexity.SATProfileCover
