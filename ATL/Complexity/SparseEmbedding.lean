import ATL.Complexity.SparseCompact

/-! No declared variable dimension appears in the source. Reading a
name and locating its first occurrence are inside the measured map. -/
namespace ATL.Complexity.Sparse
open Encoding Block.Paper SingleArena
variable {k : Nat} {B E : Type}

noncomputable def image (f : Expr (Fin k) Nat) := SingleLiteral.image (compact (rename bits f))

theorem mentions (r : B → E) (f : Expr (Fin k) B) :
    SingleLiteral.mentions (rename r f) = SingleLiteral.mentions f := by
  funext a
  induction f <;> simp [SingleLiteral.mentions,rename, *]

theorem support (f : Expr (Fin k) Nat) :
    SingleLiteral.mentions (image f) = SingleLiteral.mentions f := by
  rw [image,SingleLiteral.support,compact,mentions,mentions]

theorem equivalent (pos : 0 < k) (f : Expr (Fin k) Nat) :
    printed pos (image f) ↔ Satisfiable pos f := by
  rw [image,SingleLiteral.image_sat pos,sat,names]

theorem size (f : Expr (Fin k) Nat) :
    nodes (image f) ≤ 3*((2*(nodes f+4)+21)*(5*nodes f)+26*(nodes f+4)+59) := by
  have a := SingleLiteral.image_size (compact (rename bits f))
  simpa only [image,compact,table,List.length_append,List.length_cons,List.length_nil,
    nodes_eq,rename_nodes,Nat.add_assoc] using a

noncomputable def writer (w : Word) := SingleLiteral.translate (compress w)

theorem exact (pos : 0 < k) (f : Expr (Fin k) Nat) :
    writer (inputWord f) = BlockWriter.Primitive.inputWord (image f) := by
  rw [writer,inputWord,compress_eq,SingleLiteral.translate_tree pos]
  rfl

theorem timed : HardWriter.Timed writer := by
  open ATSRetained.Family in
    have h : Emit (source 0 0 0) id := input (source 0 0 0) (some ATSOracleTape.Setup.Axis.word)
    have g : Emit (source 0 0 0) writer := StackPort.output (u:=compress) (f:=SingleLiteral.translate) (compressEmit h) SingleLiteral.translate_timed
    exact Implicit.Projection.port ((source_iff 0 0 0 _).mp g) (LiteralMachine.nonempty _)

theorem embedding :
    ∃ n a, ∃ T : Transducer n a, ∃ d : Nat,
      ∀ {r : Nat} (pos : 0 < r) (f : Expr (Fin r) Nat),
        ∃ t ≤ ((inputWord f).length+2)^d, T.FirstHalt (inputWord f) t ∧
          T.output (inputWord f) t = BlockWriter.Primitive.inputWord (image f) ∧
          ¬ SingleLiteral.closed (image f) ∧
          SingleLiteral.mentions (image f) = SingleLiteral.mentions f ∧
          (printed pos (image f) ↔ Satisfiable pos f) := by
  obtain ⟨n,a,T,d,time⟩ := timed
  refine ⟨n,a,T,d,fun pos f => ?_⟩
  obtain ⟨t,le,stop,out⟩ := time (inputWord f)
  exact ⟨t,le,stop,out.trans (exact pos f),SingleLiteral.occurs _,support f,equivalent pos f⟩

end ATL.Complexity.Sparse
