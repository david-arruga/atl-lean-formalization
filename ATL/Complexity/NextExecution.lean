import ATL.Complexity.NextCall

/-! Composition from stack lookup through the index and both sweeps
to the final stack write. The fuel bounds the first halt. -/
namespace ATL.Complexity.NextExecution
open WordISA NextCode WordPath IndexMemory NextCall
variable (a : Args) (m : Mem) (T : Fin a.q → Bool) (es : WorklistMap.Edges a.n)

def fuel := 24*a.n+36*a.e+18*a.q+18
def run := execute (cpu a) (fuel a) (init m)

def Answers (v : Vector Bool a.q) (z : Config) :=
  z.pc = .done ∧ z.m.ids = put m.ids (a.top-1) a.row ∧
  (∀ i : Fin a.q, z.m.bits (dest a+i.val) = v[i.val].toNat) ∧
  NextSweep.Frame m.bits z.m.bits (dest a) (dest a+a.q)

variable {B : Nat} (h : Ready a m T B) (len : es.length = a.e)
  (input : EndpointBanks.Holds m.input es)
include h len input

theorem path :
    ∃ d ≤ fuel a, ∃ z, Path (cpu a) B (init m) d z ∧
      Answers a m (SparseNext.applyGraph T es h.count) z ∧
      (∀ i : Fin a.n, z.m.tmp i.val = (NextVectors.middle a T es i).toNat) ∧
      NextSweep.Frame m.tmp z.m.tmp 0 a.n := by
  obtain ⟨rep,n,l,f,s,p⟩ := IndexLift.forward a m es len input
    (one a m T h) h.size h.edges (regs a m)
  let u := {m with rows := IndexLift.index a m}
  have src : f.src = addr a m := s.1
  have dst : f.dst = dest a := s.2
  have vr : NextRow.Valid a u true (SparseSolve.target T)
      (Attractor.Indexed.build es).succ B f := by
    refine ⟨one a m T h,h.size,h.edges,h.count,?_,by rw [dst]; exact h.space,?_,rep⟩
    · rw [src]; have := earlier a m T h; have := h.space; omega
    · rw [src]; exact pass a m T h
  obtain ⟨k,c,g,w,b,_,mid,out,r,o,q⟩ := NextVectors.both a u T es len f vr
  rw [dst] at r o
  have z := leave a m T h g {u with tmp := w,bits := b}
  refine ⟨5+(n+((k+3)+1)),?_,_,join (entry a m T h)
    (join p (.step rfl trivial (join q z))),⟨rfl,rfl,r,o⟩,mid,out⟩
  unfold IndexPasses.ticks at l
  unfold fuel
  omega

theorem complete :
    (∃ d ≤ fuel a, Path (cpu a) B (init m) d (run a m)) ∧
    Answers a m (SparseNext.applyGraph T es h.count) (run a m) ∧
    Fits B (run a m).f := by
  obtain ⟨d,l,z,p,r,_⟩ := path a m T es h len input
  rw [run,stops p ((halt a z).mpr r.1) l]
  refine ⟨⟨d,l,p⟩,r,registers a code p ?_⟩
  intro idx
  cases idx <;> exact Nat.zero_le _

end ATL.Complexity.NextExecution
