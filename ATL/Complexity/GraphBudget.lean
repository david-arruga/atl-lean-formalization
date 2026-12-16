import ATL.Complexity.WordEval

/-! Block budgets for endpoint indexing, two X passes and a full
counter solve. The arena emitter and formula scheduling are separate. -/
namespace ATL.Complexity.GraphBudget
open WorklistMap IndexMemory IndexBuild WordPath EndpointBanks IndexPasses
open Attractor.Indexed OutgoingWork

variable {n q : Nat} (es : Edges n) (a : IndexKernel.Input)

def sources (q n : Nat) (cap : q ≤ n) : List (Fin n) :=
  (List.finRange q).map fun i => ⟨i.val,Nat.lt_of_lt_of_le i.isLt cap⟩

theorem distinct (cap : q ≤ n) : (sources q n cap).Nodup := by
  apply List.pairwise_map.mpr
  refine List.Pairwise.imp ?_ (List.nodup_finRange _)
  intro x y h e
  have g := congrArg Fin.val e
  exact h (Fin.ext g)

def scans (l : List (Fin n)) := (l.map (fun i => ((build es).succ i).length+2)).sum

theorem scanBound (l : List (Fin n)) (h : l.Nodup) :
    scans es l ≤ es.length + 2*l.length := by
  have e : scans es l = scan es l + 2*l.length := by
    clear h
    induction l with
    | nil => rfl
    | cons i l ih =>
      unfold scans scan at *
      simp only [List.map_cons,List.sum_cons,List.length_cons]
      omega
  rw [e]
  exact Nat.add_le_add_right (bound es l h) _

def next (cap : q ≤ n) :=
  ticks n es.length + scans es (List.finRange n) + scans es (sources q n cap)

theorem nextBound (cap : q ≤ n) : next es cap ≤ 5*n+13*es.length+2*q+2 := by
  have x := scanBound es _ (List.nodup_finRange n)
  have y := scanBound es _ (distinct cap)
  rw [List.length_finRange] at x
  rw [show (sources q n cap).length = q by simp [sources]] at y
  unfold next ticks
  omega

theorem forward (h : Holds a es) (r : Rows) :
    let z := WordSolve.index a n es.length r
    Path (IndexKernel.machine a es.length) (n+es.length)
      ⟨.reset n,r⟩ (ticks n es.length) ⟨.done,z⟩ ∧
    ∀ (f : Fin n → Bool) (all : Bool) (i : Fin n),
      Path (WordFold.machine z f all) (n+es.length) ⟨.start i.val,all⟩
        (((build es).succ i).length+2) ⟨.done,WordFold.reduce f all ((build es).succ i)⟩ := by
  obtain ⟨z,c,p,_⟩ := complete a (n+es.length) ⟨r,r⟩ es h (by omega) (by omega)
  have u : WordSolve.index a n es.length r = z.out := congrArg IndexKernel.State.rows (result p)
  dsimp only
  rw [u]
  exact ⟨p,fun f all i => WordFold.row _ f all c.1 i⟩

end ATL.Complexity.GraphBudget
