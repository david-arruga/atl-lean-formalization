import ATL.Complexity.SparseBudget

/-! Exact syntax and satisfaction endpoints for the two claims.
One clock and one finite table precede all player counts and inputs. -/
namespace ATL.Complexity.Sparse
open Encoding SingleArena Block.Paper
variable {k : Nat}

theorem translate_tree (pos : 0 < k) (f : Expr (Fin k) Nat) :
    translate (inputWord f) = inputWord (target f) :=
  output pos (total_tree pos f)

theorem satisfaction (pos : 0 < k) (f : Expr (Fin k) Nat) :
    Satisfiable pos (target f) ↔ Satisfiable pos f := equivalent pos f

theorem selfEmbedding :
    ∃ n a, ∃ T : Transducer n a, ∃ d : Nat,
      ∀ {r : Nat} (pos : 0 < r) (f : Expr (Fin r) Nat),
        ∃ t ≤ ((inputWord f).length+2)^d, T.FirstHalt (inputWord f) t ∧
          T.output (inputWord f) t = inputWord (target f) ∧
          (∀ i, uses i (target f) ↔ i = 0) ∧
          SingleLiteral.mentions (target f) = SingleLiteral.mentions f ∧
          (inputWord (target f)).length ≤ bound r (inputWord f).length ∧
          (Satisfiable pos (target f) ↔ Satisfiable pos f) := by
  obtain ⟨n,a,T,d,time⟩ := translateTimed
  refine ⟨n,a,T,d,fun pos f => ?_⟩
  obtain ⟨t,le,stop,out⟩ := time (inputWord f)
  exact ⟨t,le,stop,out.trans (translate_tree pos f),(targetSpec f).1,(targetSpec f).2.1,
    bitsBound f,satisfaction pos f⟩

theorem nonempty (pos : 0 < k) (f : Expr (Fin k) Nat) : inputWord f ≠ [false] := by
  intro e
  have a := congrArg List.length e
  rw [length,List.length_cons,List.length_nil] at a
  omega

theorem rejected {w : Word} (h : ¬ ∃ k, 0 < k ∧ ∃ f : Expr (Fin k) Nat, w = inputWord f) :
    translate w = [false] := by
  have bad : total w = [false] := by
    unfold total
    split
    · rename_i test
      unfold writer SingleLiteral.translate
      by_cases ok : BlockWriter.Primitive.valid (compress w)
      · obtain ⟨r,b,pos,g,e⟩ := BlockWriter.Primitive.reading ok
        apply False.elim
        apply h
        refine ⟨r,pos,rename number (rename (readName (records (ATSPromise.Count.rest w))) g),?_⟩
        rw [inputWord,rename_inverse number bits bits_number]
        rw [checkBack,e,onTree _ g pos] at test
        exact test.symm
      · rw [BlockWriter.Primitive.total,if_neg ok]
        exact LiteralMachine.reject (fun z => Bool.false_ne_true z.1.1)
    · rfl
  rw [translate,bad,if_pos rfl]

theorem domain (w : Word) :
    translate w ≠ [false] ↔ ∃ k, 0 < k ∧ ∃ f : Expr (Fin k) Nat, w = inputWord f := by
  constructor
  · exact fun h => Classical.byContradiction (fun u => h (rejected u))
  · rintro ⟨r,pos,f,rfl⟩
    rw [translate_tree pos]
    exact nonempty pos _

end ATL.Complexity.Sparse
