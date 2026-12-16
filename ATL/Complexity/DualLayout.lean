import ATL.Complexity.DualPass

/-! The output is the ordered pair of forward and reverse indices
built from the same occurrence slots. No assumptions on old rows. -/
namespace ATL.Complexity.DualLayout
open WordISA IndexMemory IndexBuild WordPath DualPass
variable (a : Args) (x : IndexKernel.Input) (g : Store)

def fuel := 12*a.n+44*a.e+12

def run := execute (DualPass.machine a x) (fuel a) (enter x false g)

theorem path {B : Nat} (es : WorklistMap.Edges a.n) (len : es.length = a.e)
    (input : EndpointBanks.Holds x es) (one : 1 ≤ B) (room : a.n+a.e ≤ B) :
    ∃ d ≤ fuel a, ∃ t, Correct t es ∧
      Path (DualPass.machine a x) B (enter x false g) d (.done t) := by
  obtain ⟨t,c,p,r⟩ := IndexPasses.complete x B g es input (by omega) (by omega)
  rw [len] at p r
  obtain ⟨u,l,h⟩ := direction a x false g.incoming g.out t.out one (by omega) p
  obtain ⟨v,k,f⟩ := direction a x true t.out g.incoming t.incoming one (by omega) r
  refine ⟨u+v,?_,t,c,join h f⟩
  unfold IndexPasses.ticks at l k
  unfold fuel
  omega

theorem correct (es : WorklistMap.Edges a.n) (len : es.length = a.e)
    (input : EndpointBanks.Holds x es) :
    ∃ t, run a x g = .done t ∧ Correct t es := by
  obtain ⟨_,l,t,h,p⟩ := path a x g (B := a.n+a.e+1) es len input (by omega) (by omega)
  exact ⟨t,by rw [run,stops p rfl l],h⟩

end ATL.Complexity.DualLayout
