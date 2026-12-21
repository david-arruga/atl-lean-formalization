import ATL.Encoding.RelationChoicePorts

/-! Emit the entire comparison word into an arbitrary bit consumer.
The consumer and the arithmetic are unrestricted at this level. -/
namespace ATL.Encoding.Listed.Relation.ChoiceGraph
open ATL.Complexity ClaimGame Vertex

namespace Rows
open ClaimGame.Stream
variable {σ : Type} (emit : σ → Bool → σ)
  {S : Type} {A : S → Type} {size : S → Nat} {q r : Nat}
  (G : Arena S A) (codes : ∀ s, Numbering (A s) (size s))
  (ids : Numbering (Vertex A) q) (marks : Numbering (Sigma A) r)

theorem fold_fn {α : Type} {m : Nat} (f : Fin m → α) (g : σ → α → σ) (z : σ) :
    (List.ofFn f).foldl g z = visit m (fun u i => g u (f i)) z := by
  rw [visit_eq,← List.foldl_map (f := f) (g := g)]
  simp only [List.finRange,List.map_ofFn,Function.comp_def]

def send (z : σ) (i : Fin q) := index emit i (header emit 1 z)

theorem send_eq (z : σ) (i : Fin q) : send emit z i = (dest i).foldl emit z := by
  rw [send,dest,index,emitIndex_eq,header_eq,List.foldl_append]

def writeBatch (z : σ) (b : Batch (Vertex A)) :=
  visit b.count (fun u i => send emit u (ids.encode (b.get i))) (header emit b.count z)

theorem batch_eq (z : σ) (b : Batch (Vertex A)) :
    writeBatch emit ids z b =
      (putHeader b.list.length [] ++ (b.list.map ids.encode).flatMap dest).foldl emit z := by
  rw [List.foldl_append,List.foldl_flatMap,List.foldl_map,Batch.list,List.length_ofFn,fold_fn]
  simp only [writeBatch,send_eq,header_eq]

def writeRow (z : σ) (i : Fin q) :=
  let v := ids.decode i
  let z := visit (r+1) (fun u j => emit u (color marks (label G v) j)) z
  writeBatch emit ids z (ports G codes v)

theorem writeRow_eq (s : S) (b : Bool) (z : σ) (i : Fin q) :
    writeRow emit G codes ids marks z i =
      (row (graph G codes ids marks s b) i).foldl emit z := by
  unfold writeRow
  rw [batch_eq,ports_eq,row,List.foldl_append]
  simp only [graph,List.length_map,Vector.toList_ofFn,List.foldl_append,fold_fn]

variable {n a H : Nat} (M : Machine n a)

def localRow (w : Word) (z : σ) (i : Fin (vertexCount n a H)) :=
  let ids := numberedVertices n a H
  writeRow emit (localArena M w (ids.decode i)) ClaimGame.choices ids (tags n a H) z i

theorem localRow_eq (w : Word) (b : Bool) (z : σ) (i : Fin (vertexCount n a H)) :
    localRow emit M w z i = (row (sideGraph M (M.circle H w) b) i).foldl emit z := by
  rw [sideGraph,← writeRow_eq]
  simp only [localRow,writeRow,ports_local]
  rfl

def writeTable (H : Nat) (w : Word) (z : σ) :=
  visit (vertexCount n a H) (localRow emit M w) z

theorem writeTable_eq (H : Nat) (w : Word) (b : Bool) (z : σ) :
    writeTable emit M H w z =
      (Preamble.table (sideGraph M (M.circle H w) b)).foldl emit z := by
  rw [table_eq,List.foldl_flatMap,writeTable,visit_eq]
  exact congrArg (fun f => (List.finRange _).foldl f z)
    (funext fun u => funext (localRow_eq emit M w b u))

def write (k : Nat) (w : Word) (z : σ) :=
  let H := height k w
  let ids := numberedVertices n a H
  let start := fun b => ids.encode (.base .root b)
  let pre := header emit (entryCount n a H+1) (header emit 1 z)
  let body := fun u b => writeTable emit M H w
    (index emit (start b) (header emit (vertexCount n a H) u))
  body (emit (body pre false) true) true

theorem write_eq (k : Nat) (w : Word) (z : σ) :
    write emit M k w z = (reductionWord M k w).foldl emit z := by
  rw [reductionWord,output,Preamble.framing]
  simp only [write,List.foldl_append,List.foldl_cons,List.foldl_nil,header_eq,index,emitIndex_eq]
  rw [writeTable_eq emit M _ _ true,writeTable_eq emit M _ _ false]
  rfl

def streamed (k : Nat) (w : Word) : Word :=
  (write (fun xs b => b :: xs) M k w []).reverse

theorem streamed_eq (k : Nat) (w : Word) : streamed M k w = reductionWord M k w := by
  rw [streamed,write_eq]
  simp

theorem writers_of_stream
    (writer : ∀ {m e} (D : Machine m e) (k : Nat), LogSpaceMap (streamed D k)) : Writers := by
  intro m e D k
  exact ⟨streamed D k,writer D k,fun w => by rw [streamed_eq]; exact reduction_presents ..⟩

end Rows

end ATL.Encoding.Listed.Relation.ChoiceGraph
