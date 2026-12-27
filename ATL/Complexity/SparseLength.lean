import ATL.Complexity.SparseTotal

/-! No declared maximum or unary name is hidden in the input length.
The header is the player count. Each occurrence pays for its own
binary index. Decoding is unique for each fixed player count. -/
namespace ATL.Complexity.Sparse
open Encoding Block.Paper SingleArena ATSFlagScan ATSPromise
variable {k : Nat}

theorem raw_injective {f g : Expr (Fin k) Word} (h : raw f = raw g) : f = g := by
  have t : tokens f = tokens g := by
    apply unique
    exact (Count.fields (readHeader_putHeader ..)).2.symm.trans
      ((congrArg Count.rest h).trans (Count.fields (readHeader_putHeader ..)).2)
  have e := (compress_eq f).symm.trans ((congrArg compress h).trans (compress_eq g))
  unfold compact table at e
  rw [t] at e
  have a := congrArg (rename (recoverName (table g))) (SingleLiteral.injective e)
  unfold table at a
  rw [restore _ f (by rw [t]; exact fun _ => List.mem_append_left _),
    restore _ g (fun _ => List.mem_append_left _)] at a
  exact a

theorem injective {f g : Expr (Fin k) Nat} (h : inputWord f = inputWord g) : f = g := by
  have a := congrArg (rename number) (raw_injective (f:=rename bits f) (g:=rename bits g) h)
  rwa [rename_inverse bits number number_bits,rename_inverse bits number number_bits] at a

def cost : Expr (Fin k) Nat → Nat
  | .atom n => 3 + 2*(n+1).log2
  | .bot => 3
  | .imp f g => 9 + cost f + cost g
  | .next _ f | .always _ f => 9 + 2*k + cost f
  | .until _ f g => 9 + 2*k + cost f + cost g

theorem joined (xs ys : List Word) :
    packets (xs ++ ys) = packets xs ++ packets ys := by simp only [packets,ATSRetained.Family.seq_append]

theorem payload (f : Expr (Fin k) Nat) :
    (packets (tokens (rename bits f))).length = cost f := by
  have base : (packets []).length = 0 := rfl
  induction f <;> simp only [cost,rename,tokens,consPacket,joined,List.length_append,flags_length,
    List.length_cons,List.length_nil,name_length,LiteralMachine.arrow,BlockWriter.x,
    BlockWriter.g,BlockWriter.u,Vector.length_toList, *] <;> omega

theorem length (f : Expr (Fin k) Nat) : (inputWord f).length = k+1+cost f := by
  rw [inputWord,raw,putHeader_length,payload]

theorem onInput (pos : 0 < k) (f : Expr (Fin k) Nat) :
    language pos (inputWord f) ↔ Satisfiable pos f := by
  constructor
  · rintro ⟨g,e,h⟩
    exact (injective e).symm ▸ h
  · exact fun h => ⟨f,rfl,h⟩

end ATL.Complexity.Sparse
