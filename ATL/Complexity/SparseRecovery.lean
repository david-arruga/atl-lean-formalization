import ATL.Complexity.SparseEmbedding

/-! Recover the sparse stream from a compact tree and the original
records. This will give a canonicality test, including for invalid
inputs on which padding or a default record was used. -/
namespace ATL.Complexity.Sparse
open Encoding Block.Paper SingleArena ATSPromise ATSPromise.Syntax ATSPromise.Checked ATSFlagScan
variable {k p : Nat}

def fetch (xs : List Word) (n : Nat) : Word := xs[n]?.getD []
def readName (xs : List Word) (i : Fin p) := (fetch xs i.val).tail

open Classical in
noncomputable def piece (xs : List Word) (k p : Nat) (w : Word) : Word :=
  let v := Destination.decodedValue p (w.drop 3)
  if tagAt false false false w then
    if v = 0 then flags [false] else flags (true :: (fetch xs (v-1)).tail)
  else if tagAt false true false w then flags (false :: LiteralMachine.arrow)
  else flags (false :: w.take (3+k))

theorem positions (xs : List Word) (f : Expr (Fin k) (Fin p)) (r : Word) :
    (FlatSAT.windows (wire f) r).flatMap (piece xs k (p+1)) =
      packets (tokens (rename (readName xs) f)) := by
  induction f generalizing r <;>
    simp only [wire,FlatSAT.windows,List.flatMap_cons,List.flatMap_nil,List.flatMap_append,
      List.append_nil,rename,tokens, *] <;>
    simp [packets,ATSRetained.Family.Access.sequence,piece,tagAt,putTree,ATSCell.indexValue,
      BlockWriter.x,BlockWriter.g,BlockWriter.u,show 3+k=k+1+1+1 by omega,List.take_succ_cons,
      readName]

noncomputable def reconstruct (xs : List Word) (v : Word) :=
  let k := (players v).val
  let p := (atoms v).val
  putHeader k (BlockWriter.scan k p (FlatSAT.payloadOf v) (piece xs k p))

theorem onTree (xs : List Word) (f : Expr (Fin k) (Fin p)) (pos : 0 < k) :
    reconstruct xs (BlockWriter.Primitive.inputWord f) = raw (rename (readName xs) f) := by
  have a := header ⟨k,pos⟩ (putHeader (p+1) (putTree (wire f) []))
  have b := header ⟨p+1,by omega⟩ (putTree (wire f) [])
  dsimp only [reconstruct,BlockWriter.Primitive.inputWord,encodeFormula,putFormula,players,atoms,
    FlatSAT.payloadOf]
  rw [a.2.1,a.2.2,b.2.1,b.2.2,BlockWriter.scan_eq,positions]
  rfl

noncomputable def checkBack (w : Word) := reconstruct (records (Count.rest w)) (compress w)

theorem identity (f : Expr (Fin k) Word) (pos : 0 < k) : checkBack (raw f) = raw f := by
  have e : Count.rest (raw f) = packets (tokens f) :=
    (Count.fields (readHeader_putHeader ..)).2
  rw [checkBack,e,complete,compress_eq,onTree _ _ pos]
  have a : rename (readName (table f)) (compact f) = f :=
    restore (table f) f (fun _ m => List.mem_append_left _ m)
  exact congrArg raw a

end ATL.Complexity.Sparse
