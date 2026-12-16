import ATL.Complexity.NextPass

/-! Enter the row, call the fold, store one bit and increment.
The cost includes both transfers of control. -/
namespace ATL.Complexity.NextRow
open WordISA NextCode WordPath NextOperand IndexMemory NextPass
variable (a : Args) (m : Mem) (all : Bool) (t : Fin a.n → Bool)
  (G : Fin a.n → List (Fin a.n)) {B : Nat}

structure Valid (B : Nat) (f : File) : Prop where
  one : 1 ≤ B
  size : a.n ≤ B
  edges : a.e ≤ B
  cap : a.q ≤ a.n
  child : f.src+a.q ≤ B
  out : f.dst+a.q ≤ B
  read : Reads a m all t f.src
  rep : Represents m.rows a.e G

variable {a m all t G}

theorem size {f : File} (h : Valid a m all t G B f) : count a all ≤ B := by
  have := h.size
  have := h.cap
  unfold count
  split <;> omega

theorem keep {f g : File} (h : Valid a m all t G B f) (s : IndexSimulation.Same f g) :
    Valid a m all t G B g :=
  ⟨h.one,h.size,h.edges,h.cap,by rw [s.1]; exact h.child,by rw [s.2]; exact h.out,
    by rw [s.1]; exact h.read,h.rep⟩

theorem run (f : File) (h : Valid a m all t G B f) (b : Bank)
    (i : Fin a.n) (idx : i.val = f.i) (lt : f.i < count a all) :
    ∃ d ≤ 7*((G i).length+2)+4, ∃ g, g.i = f.i+1 ∧ IndexSimulation.Same f g ∧
      Path (cpu a) B ⟨.row all,f,replace m all b⟩ d
        ⟨.row all,g,replace m all (put b (base all f+f.i) (WordFold.reduce t all (G i)).toNat)⟩ := by
  have rep : Represents (replace m all b).rows a.e G := by cases all <;> exact h.rep
  obtain ⟨n,l,z,s,p⟩ := FoldLift.row a _ all t h.one h.size h.edges f h.child
    (stable a m all t _ h.read b) rep i idx.symm
  have sz := size h
  obtain ⟨r,k,g,u,w,q⟩ := NextPass.store a m all h.one z
    (by rw [s.2.2]; exact h.out) b (WordFold.reduce t all (G i)) (by rw [s.1]; exact lt) sz
  rw [s.1] at p
  rw [s.1,show base all z = base all f by simp only [base,s.2.2]] at q
  exact ⟨n+r+1,by omega,g,by rw [u,s.1],⟨w.1.trans s.2.1,w.2.trans s.2.2⟩,by
    refine .step rfl (check a _ all f B (by omega) sz) ?_
    rw [test,if_pos lt]
    exact join p q⟩

end ATL.Complexity.NextRow
