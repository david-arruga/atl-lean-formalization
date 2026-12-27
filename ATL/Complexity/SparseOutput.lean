import ATL.Complexity.SparseUpper

/-! Put the unique letter at index zero. There is no additional
signature or dimension field. The sparse printer reads the literal
word, including the falsity slot, inside the time bound. -/
namespace ATL.Complexity.Sparse
open Encoding ATSPromise ATSRetained.Family SingleArena Block.Paper
variable {k : Nat} {B : Type}

def firstName (g : Expr (Fin k) (Fin 1)) := rename Fin.val g

theorem unused (f : Expr (Fin k) B) : (∃ a, uses a f) ↔ ¬ SingleLiteral.closed f := by
  induction f <;> simp only [uses,SingleLiteral.closed,exists_or, *] <;> grind

theorem unchanged (g : Expr (Fin k) (Fin 1)) (a : Nat) :
    uses a (firstName g) ↔ a = 0 ∧ ¬ SingleLiteral.closed g := by
  unfold firstName
  induction g with
  | atom i => simp [rename,uses,SingleLiteral.closed,show i = 0 by omega]
  | _ => simp only [rename,uses,SingleLiteral.closed, *] <;> grind

theorem sole (s : Bool) {g : Expr (Fin k) (Fin 1)} (h : ¬ SingleLiteral.closed g) :
    oneName s (firstName g) :=
  ⟨fun a b i j => ((unchanged g a).mp i).1.trans ((unchanged g b).mp j).1.symm,
   fun _ => ⟨0,(unchanged g 0).mpr ⟨rfl,h⟩⟩⟩

theorem oneTree (s : Bool) (pos : 0 < k) {g : Expr (Fin k) (Fin 1)}
    (h : ¬ SingleLiteral.closed g) :
    single s pos (inputWord (firstName g)) ↔ printed pos g := by
  rw [onSingle,and_iff_right (sole s h)]
  rfl

theorem erase (g : Expr (Fin k) (Fin 1)) :
    rename (readName []) g = rename bits (firstName g) := by
  unfold firstName
  induction g with
  | atom i => rw [show i = 0 by omega,rename,rename,rename]; change Expr.atom [] = Expr.atom (bits 0); rw [bits]
  | _ => simp only [rename, *]

noncomputable def printOne (v : Word) := reconstruct [] v

theorem printedWord (pos : 0 < k) (g : Expr (Fin k) (Fin 1)) :
    printOne (BlockWriter.Primitive.inputWord g) = inputWord (firstName g) := by
  rw [printOne,onTree _ g pos,erase,inputWord]

theorem printAfter {f : Word → Word} (h : HardWriter.Timed f) :
    HardWriter.Timed (fun w => printOne (f w)) := by
  have g : Emit (source 0 0 0) id := input (source 0 0 0) (some ATSOracleTape.Setup.Axis.word)
  have a : ArrayOf (source 0 0 0) id (fun _ => []) := fixed _ []
  have e := reconstructEmit a (StackPort.output g h)
  apply Implicit.Projection.port ((source_iff 0 0 0 _).mp e)
  intro z
  have b := congrArg List.length z
  rw [reconstruct,putHeader_length,List.length_nil] at b
  omega

end ATL.Complexity.Sparse
