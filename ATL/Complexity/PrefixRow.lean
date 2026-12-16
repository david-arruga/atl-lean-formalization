import ATL.Complexity.PrefixWidth

/-! A complete row invocation with two independent stopping tests.
The fuel is computed from stored lengths. Neither ranks nor edge lists
are used as executable input. -/
namespace ATL.Complexity.PrefixRow
open ActiveMenus EndpointLeaf EndpointPair PrefixMachine WordPath RankStream
variable {q B : Nat} (d : Config q) (c : Cursor)

def start : State := ⟨.down d.height 0,fun _ => (0,0),⟨c,0⟩⟩
def run := (execute (machine d) (8*d.row.ys.size) (start d c)).s.c

structure Valid (B : Nat) (xs : List Entry) : Prop where
  bd : Bound d B
  fit : Fits d xs
  depth : xs.length = d.height
  aligned : volume xs = d.row.ys.size
  rem : d.row.ys.size ≤ c.left
  top : c.left ≤ d.row.m

variable (xs : List Entry) (v : Valid d c B xs)
include v

theorem path :
    ∃ t, Path (machine d) B (start d c) (cost xs+1)
      ⟨.done,t,scatter d.row ⟨c,0⟩ (ranks d.mask xs 0)⟩ ∧ cost xs+1 ≤ 8*d.row.ys.size := by
  obtain ⟨u,h,_⟩ := PrefixTrace.walk d v.bd xs v.fit (Nat.le_of_eq v.depth)
    0 (fun _ => (0,0)) ⟨c,0⟩ (by simp [v.aligned]) (by simp [v.aligned])
      (by rw [v.aligned]; exact v.rem) v.top
  rw [v.depth] at h
  refine ⟨u,join h (.step rfl ⟨Nat.le_refl _,v.bd.depth,by simp⟩ ?_),?_⟩
  · simp only [machine,tick,if_true]
    exact .refl _
  · have := PrefixMachine.linear xs
    have := RankStream.linear xs
    rw [← v.aligned]
    omega

theorem correct :
    run d c = fill d.row.m c ((ranks d.mask xs 0).map fun i => (d.row.src.val,d.row.base+i))
      (GuardedRead.edges d.row.keep d.row.src d.row.base (ranks d.mask xs 0) d.row.ys) ∧
    PrefixWidth.run d = ProposalStream.width d.mask xs := by
  obtain ⟨_,p,h⟩ := path d c xs v
  constructor
  · rw [run,stops p rfl h]
    simp only [writes,Nat.zero_add]
    rfl
  · exact PrefixWidth.correct d v.bd xs v.fit v.depth
      (by rw [v.aligned]; have := v.bd.offset; omega)

end ATL.Complexity.PrefixRow
