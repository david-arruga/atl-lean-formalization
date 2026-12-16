import ATL.Complexity.TemporalPath

/-! Connect the marks to the previous stored solver. The older
reference may use different initial bank contents. -/
namespace ATL.Complexity.TemporalReference
open WordISA WordPath IndexMemory TemporalPorts
variable (a : Args) (m : Mem) (player : Bool) {B : Nat}
open PathEmbedding TemporalCPU
variable (g : IndexBuild.Store) (w : PendingStack.Work)
  (t : Fin a.q → Bool) (es : WorklistMap.Edges a.n)
local notation "M" => TemporalCPU.machine a m player g w

def vector (a : Args) (m : Mem) (player : Bool) (t : Fin a.q → Bool) :=
  let z := CounterSolve.run (n := a.n) (WordSolve.both m.input a.n a.e WordRegion.store)
    (SparseSolve.owner a.q player) (SparseSolve.target (WorkCode.goal player t))
    WordRegion.work (3*a.n+2*a.e+2)
  Vector.ofFn fun i : Fin a.q => z.w.seen i.val == 1

theorem agree (cap : a.q ≤ a.n) (len : es.length = a.e) (input : EndpointBanks.Holds m.input es)
    (i : Fin a.q) :
    (vector a m player t)[i.val] = TemporalPath.mark a player t es cap i := by
  apply Bool.eq_iff_iff.mpr
  rw [vector,Vector.getElem_ofFn,beq_iff_eq,← len]
  exact WordSolve.marks es (SparseSolve.owner a.q player)
    (SparseSolve.target (WorkCode.goal player t)) m.input WordRegion.store WordRegion.work
    input ⟨i.val,Nat.lt_of_lt_of_le i.isLt cap⟩

theorem call (h : Valid a m player B)
    (bits : ∀ i : Fin a.q, m.bits (base a m player+i.val) = (t i).toNat)
    (len : es.length = a.e) (input : EndpointBanks.Holds m.input es) :
    let z := TemporalCPU.run a m player g w
    (∃ d ≤ fuel a, Path M B (start m) d z) ∧ (M).halt z = true ∧
      output a player z = RegionStack.push (TemporalStore.lower a m player) a.row
        (fun i : Fin a.q => flip player ((vector a m player t)[i.val])) := by
  obtain ⟨n,k,z,p,l,e⟩ := TemporalPath.path a m player g w t es h bits len input
  dsimp only
  rw [TemporalCPU.run,stops p l k]
  exact ⟨⟨n,k,p⟩,l,by simp only [agree a m player t es h.cap len input,e]⟩

end ATL.Complexity.TemporalReference
