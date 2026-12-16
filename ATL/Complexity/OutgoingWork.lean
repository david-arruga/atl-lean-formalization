import ATL.Complexity.SparseEval

/-! Bound full outgoing scans by incoming scans on the transposed
occurrence list. This includes every parallel edge. -/
namespace ATL.Complexity.OutgoingWork
open Attractor.Indexed WorklistMap

variable {n : Nat} (es : Edges n)

theorem swap (u v : Fin n) : (es.map Prod.swap).count (v,u) = es.count (u,v) := by
  induction es with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨x,y⟩ := p
    by_cases h : (x,y) = (u,v)
    · cases h; simp [ih]
    · have ne : (x,y).swap ≠ (v,u) := fun e => h (congrArg Prod.swap e)
      rw [List.map_cons,List.count_cons_of_ne ne,List.count_cons_of_ne h,ih]

theorem length (u : Fin n) :
    ((build es).succ u).length = ((build (es.map Prod.swap)).pred u).length := by
  apply List.Perm.length_eq
  apply List.perm_iff_count.mpr
  intro v
  rw [(build_counts es u v).1,(build_counts _ v u).2,swap]

def scan (xs : List (Fin n)) := (xs.map (fun i => ((build es).succ i).length)).sum

theorem bound (xs : List (Fin n)) (h : xs.Nodup) : scan es xs ≤ es.length := by
  have e : scan es xs = visits (build (es.map Prod.swap)) xs := by
    clear h
    induction xs with
    | nil => rfl
    | cons i l ih =>
      unfold scan at *
      rw [List.map_cons,List.sum_cons,length,visits,ih]
  rw [e]
  simpa using visits_le_edges (es.map Prod.swap) xs h

variable {k q p : Nat} (S : FiniteCGS k q p) (a : Fin k → Bool)
def allNodes := List.finRange (q + ProposalBlocks.total (ProposalMove.width S a))
def originals := (List.finRange q).map (Fin.castAdd (ProposalBlocks.total (ProposalMove.width S a)))

def nextWork := scan (SparseGraph.edges S a) (allNodes S a) +
  scan (SparseGraph.edges S a) (originals S a)

theorem nextBound : nextWork S a ≤ 4*S.transitionCount := by
  have d : (originals S a).Nodup := by
    apply List.pairwise_map.mpr
    refine List.Pairwise.imp ?_ (List.nodup_finRange _)
    intro x y h e
    have g := congrArg Fin.val e
    exact h (Fin.ext g)
  unfold nextWork
  have u := bound (SparseGraph.edges S a) _ (List.nodup_finRange _)
  have v := bound (SparseGraph.edges S a) _ d
  rw [SparseGraph.exact,DenseEdges.length] at u v
  rw [SparseGraph.exact]
  unfold allNodes
  omega

end ATL.Complexity.OutgoingWork
