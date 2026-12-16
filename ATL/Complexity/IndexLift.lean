import ATL.Complexity.IndexSimulation

/-! Lift an entire verified path. This simulation uses only the
forward half of the two-index specification. -/
namespace ATL.Complexity.IndexLift
open WordISA NextCode WordPath IndexSimulation

variable (a : Args) (m : Mem) {B : Nat}
local notation "M" => IndexKernel.machine m.input a.e

theorem path {s t : IndexKernel.State} {d : Nat} (h : Path M B s d t)
    (one : 1 ≤ B) (f : File) :
    ∃ n ≤ 2*d, ∃ g, Same f g ∧ Path (cpu a) B (encode m s f) n (encode m t g) := by
  induction h generalizing f with
  | refl => exact ⟨0,by omega,f,⟨rfl,rfl⟩,.refl _⟩
  | step live ok _ ih =>
    obtain ⟨u,l,g,e,p⟩ := single a m _ f one live ok
    obtain ⟨v,k,z,b,q⟩ := ih g
    exact ⟨u+v,by omega,z,⟨b.1.trans e.1,b.2.trans e.2⟩,join p q⟩

open IndexBuild IndexMemory
def index (a : Args) (m : Mem) := WordSolve.index m.input a.n a.e m.rows

theorem forward (es : WorklistMap.Edges a.n) (len : es.length = a.e)
    (h : EndpointBanks.Holds m.input es) (one : 1 ≤ B) (hn : a.n ≤ B)
    (he : a.e ≤ B) (f : File) :
    Represents (index a m) a.e (Attractor.Indexed.build es).succ ∧
    ∃ n ≤ 2*IndexPasses.ticks a.n a.e, ∃ g, Same f g ∧
      Path (cpu a) B ⟨.reset,{f with i := a.n},m⟩ n
        ⟨.indexed,g,{m with rows := index a m}⟩ := by
  obtain ⟨t,c,p,_⟩ := IndexPasses.complete m.input B ⟨m.rows,m.rows⟩ es h hn (by omega)
  rw [len] at p
  have eq : index a m = t.out := congrArg IndexKernel.State.rows (result p)
  rw [eq]
  refine ⟨by rw [← len]; exact c.1,?_⟩
  exact path a m p one f

end ATL.Complexity.IndexLift
