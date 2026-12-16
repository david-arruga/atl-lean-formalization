import ATL.Complexity.WordFold

/-! A complete X vector from the forward index. Each conjunction is
stored before disjunctions read it, regardless of parallel edges. -/
namespace ATL.Complexity.WordNext
open Encoding IndexMemory IndexBuild SharedGraph WordRegion WordFold
variable {n q : Nat} (T : Fin q → Bool)

def applyIndex (r : Rows) (n E : Nat) : Vector Bool q :=
  let v := Vector.ofFn (scan (n := n) r (SparseSolve.target T) true E)
  Vector.ofFn fun i : Fin q =>
    if h : i.val < n then scan r (fun j : Fin n => v[j.val]) false E ⟨i.val,h⟩ else false

theorem correct (es : WorklistMap.Edges n) (r : Rows)
    (h : Represents r es.length (Attractor.Indexed.build es).succ) (cap : q ≤ n) :
    applyIndex T r n es.length = SparseNext.applyGraph T es cap := by
  apply Vector.ext
  intro i hi
  simp only [applyIndex,SparseNext.applyGraph,Vector.getElem_ofFn,
    dif_pos (show i < n by omega),value r _ _ h,reduce]
  rfl

variable (z : SparseArena.Output)
def region : Vector Bool q :=
  let l := z.first ++ z.second
  applyIndex T (WordSolve.index (input l) z.limit l.length blank) z.limit l.length

theorem agree (h : Fits q z) : region T z = SharedGraph.next T z h := by
  let l := z.first ++ z.second
  let es := SparseGraph.bounded z.limit l h.endpoints
  have len : es.length = l.length := by simp [es,SparseGraph.bounded]
  have ok := WordSolve.layout es (input l) store (holds _ _ _)
  change applyIndex T (WordSolve.index (input l) z.limit l.length blank) z.limit l.length = _
  rw [← len]
  exact correct T es _ ok.1 h.capacity

end ATL.Complexity.WordNext
