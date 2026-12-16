import ATL.Complexity.NextPassBound

/-! The two scans use disjoint destinations. The conjunction bank
supplies only canonical bits, including the empty conjunction. -/
namespace ATL.Complexity.NextVectors
open WordISA NextCode WordPath IndexMemory NextPass NextSweep GraphBudget
variable (a : Args) (m : Mem) (T : Fin a.q → Bool)
  (es : WorklistMap.Edges a.n) {B : Nat}

def middle (i : Fin a.n) :=
  WordFold.reduce (SparseSolve.target T) true ((Attractor.Indexed.build es).succ i)

theorem read (w : Bank) (off : Nat)
    (r : Stored a true (SparseSolve.target T) (Attractor.Indexed.build es).succ w 0
      (List.finRange a.n)) :
    NextOperand.Reads a {m with tmp := w} false (middle a T es) off := by
  intro i
  have e := r i (List.mem_finRange i)
  rw [Nat.zero_add] at e
  exact e

theorem output (cap : a.q ≤ a.n) (w : Bank) (off : Nat)
    (r : Stored a false (middle a T es) (Attractor.Indexed.build es).succ w off
      (sources a.q a.n cap)) (i : Fin a.q) :
    w (off+i.val) = (SparseNext.applyGraph T es cap)[i.val].toNat := by
  have e := r ⟨i.val,Nat.lt_of_lt_of_le i.isLt cap⟩
    (List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩)
  simp only [SparseNext.applyGraph,Vector.getElem_ofFn]
  exact e

theorem both (len : es.length = a.e) (f : File)
    (v : NextRow.Valid a m true (SparseSolve.target T) (Attractor.Indexed.build es).succ B f) :
    ∃ d ≤ 14*a.e+18*a.n+18*a.q+5, ∃ g w b,
      IndexSimulation.Same f g ∧
      (∀ i : Fin a.n, w i.val = (middle a T es i).toNat) ∧
      Frame m.tmp w 0 a.n ∧
      (∀ i : Fin a.q, b (f.dst+i.val) = (SparseNext.applyGraph T es v.cap)[i.val].toNat) ∧
      Frame m.bits b f.dst (f.dst+a.q) ∧
      Path (cpu a) B ⟨.beginPass true,f,m⟩ d
        ⟨.endPass false,g,{m with tmp := w,bits := b}⟩ := by
  obtain ⟨n,h,u,w,s,r,o,p⟩ := NextPassBound.run a m true _ es len f v
    (List.finRange a.n) (List.nodup_finRange _) (by simp) List.length_finRange
  have vv : NextRow.Valid a {m with tmp := w} false (middle a T es)
      (Attractor.Indexed.build es).succ B u :=
    ⟨v.one,v.size,v.edges,v.cap,by rw [s.1]; exact v.child,by rw [s.2]; exact v.out,
      read a m T es w _ r,v.rep⟩
  obtain ⟨k,c,g,b,t,e,z,q⟩ := NextPassBound.run a _ false _ es len u vv
    (sources a.q a.n v.cap) (distinct v.cap) (NextPassBound.sources_order a v.cap)
    (by simp [sources,count])
  simp only [count,base,initial,if_true,Bool.false_eq_true,if_false,Nat.zero_add,s.2] at h c o z e
  refine ⟨n+(k+1),by omega,g,w,b,⟨t.1.trans s.1,t.2.trans s.2⟩,?_,o,
    output a T es v.cap b _ e,z,join p (.step rfl trivial q)⟩
  intro i
  have e' := r i (List.mem_finRange i)
  rw [show base true f+i.val = i.val by simp [base]] at e'
  exact e'

end ATL.Complexity.NextVectors
