import ATL.Complexity.SparseNames

/-! The sparse representation starts with the player count. Each
primitive constructor has one framed record. The first bit of a record
distinguishes a name from a constructor. A lone false bit denotes ⊥. -/
namespace ATL.Complexity.Sparse
open Encoding Block.Paper SingleArena
variable {k : Nat} {B E : Type}

noncomputable def tokens : Expr (Fin k) Word → List Word
  | .atom a => [true::a]
  | .bot => [[false]]
  | .imp f g => (false::LiteralMachine.arrow) :: (tokens f ++ tokens g)
  | .next C f => (false::BlockWriter.x (mask C).toList) :: tokens f
  | .always C f => (false::BlockWriter.g (mask C).toList) :: tokens f
  | .until C f g => (false::BlockWriter.u (mask C).toList) :: (tokens f ++ tokens g)

noncomputable def raw (f : Expr (Fin k) Word) := putHeader k (packets (tokens f))
noncomputable def inputWord (f : Expr (Fin k) Nat) := raw (rename bits f)
noncomputable def table (f : Expr (Fin k) Word) := tokens f ++ [[],[]]
noncomputable def compact (f : Expr (Fin k) Word) := rename (addr (table f)) f

theorem nodes_eq (f : Expr (Fin k) Word) : (tokens f).length = nodes f := by
  induction f <;> simp [tokens,nodes, *]

theorem rename_nodes (r : B → E) (f : Expr (Fin k) B) : nodes (rename r f) = nodes f := by
  induction f <;> simp [rename,nodes, *]

theorem rename_inverse (r : B → E) (s : E → B) (h : ∀ a, s (r a) = a)
    (f : Expr (Fin k) B) : rename s (rename r f) = f := by
  induction f <;> simp [rename, *]

theorem restore (xs : List Word) (f : Expr (Fin k) Word) (h : ∀ x ∈ tokens f, x ∈ xs) :
    rename (recoverName xs) (rename (addr xs) f) = f := by
  induction f with
  | atom a => exact congrArg Expr.atom (inverse (h _ (by simp [tokens])))
  | bot => rfl
  | imp f g ih jh | «until» _ f g ih jh =>
    simp only [tokens,List.mem_cons,List.mem_append] at h
    rw [rename,rename,ih (fun _ m => h _ (.inr (.inl m))),jh (fun _ m => h _ (.inr (.inr m)))]
  | next _ f ih | always _ f ih =>
    simp only [tokens,List.mem_cons] at h
    rw [rename,rename,ih (fun _ m => h _ (.inr m))]

theorem pull (pos : 0 < k) (r : B → E) (f : Expr (Fin k) B) :
    Satisfiable pos (rename r f) → Satisfiable pos f := by
  rintro ⟨S,A,D,V,s,h⟩
  rw [revalue] at h
  exact ⟨S,A,D,_,s,h⟩

theorem sat (pos : 0 < k) (f : Expr (Fin k) Word) :
    printed pos (compact f) ↔ Satisfiable pos f := by
  rw [printed_iff,← finiteMenus pos]
  refine ⟨pull pos _ f,fun h => ?_⟩
  apply pull pos (recoverName (table f))
  rw [compact,restore _ _ (by intro x m; exact List.mem_append_left _ m)]
  exact h

end ATL.Complexity.Sparse
