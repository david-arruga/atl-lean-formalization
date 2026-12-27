import ATL.Complexity.SparsePrefix

/-! Inspect the output of one finite table on the entire input
language. The tree equality does not depend on satisfiability.
The decoder is used in the statement, never as an unpaid stage. -/
namespace ATL.Complexity.Sparse.Reader
open Encoding SingleArena Block.Paper
variable {k : Nat}

theorem domain (pos : 0 < k) (w : Word) :
    read k (translate w) = (read k w).map target := by
  by_cases h : ∃ r, 0 < r ∧ ∃ f : Tree r, w = inputWord f
  · obtain ⟨r,hr,f,rfl⟩ := h
    rw [translate_tree hr]
    by_cases b : r = k
    · subst r
      rw [ok_tree,ok_tree]; rfl
    · simp [read,inputWord,raw,readHeader_putHeader,b]
  · have a : read k w = none := by
      cases e : read k w with
      | none => rfl
      | some f => exact (h ⟨k,pos,f,(exact w f).mp e⟩).elim
    rw [rejected h,a]
    simp [read,readHeader,Ne.symm (Nat.ne_of_gt pos)]

theorem reduction :
    ∃ n a, ∃ T : Transducer n a, ∃ d : Nat, ∀ w,
      ∃ t ≤ (w.length+2)^d, T.FirstHalt w t ∧ T.output w t = translate w ∧
        ∀ {r : Nat} (pos : 0 < r),
          read r (T.output w t) = (read r w).map target ∧
          ∀ s, single s pos (T.output w t) ↔ language pos w := by
  obtain ⟨n,a,T,d,time⟩ := translateTimed
  refine ⟨n,a,T,d,fun w => ?_⟩
  obtain ⟨t,le,stop,out⟩ := time w
  refine ⟨t,le,stop,out,fun pos => ?_⟩
  rw [out]
  exact ⟨domain pos w,fun s => selfCorrect s pos w⟩

theorem hardness (pos : 0 < k) {L : Language} (h : InEXPTIME L) :
    ∃ n a, ∃ T : Transducer n a, ∃ d : Nat, ∀ w,
      ∃ t ≤ (w.length+2)^d, T.FirstHalt w t ∧
        ∃ g : Tree k, T.output w t = inputWord g ∧ read k (T.output w t) = some g ∧
          (∀ i, uses i g ↔ i = 0) ∧ (∀ i, ¬ SingleLiteral.mentions g i) ∧
          (Satisfiable pos g ↔ L w) ∧ ∀ s, single s pos (T.output w t) ↔ L w := by
  obtain ⟨n,a,T,d,time⟩ := singleRun pos h
  refine ⟨n,a,T,d,fun w => ?_⟩
  obtain ⟨t,le,stop,g,out,z⟩ := time w
  exact ⟨t,le,stop,g,out,(exact _ _).mpr out,z⟩

end ATL.Complexity.Sparse.Reader
