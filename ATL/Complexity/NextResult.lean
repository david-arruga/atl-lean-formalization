import ATL.Complexity.NextExecution

/-! The subroutine writes the same entire bit and reference banks
as the specification. Equality includes every unused address. -/
namespace ATL.Complexity.NextResult
open WordISA NextCode WordPath IndexMemory NextCall NextExecution
variable (a : Args) (m : Mem)

def stack (a : Args) (m : Mem) : RegionBank.Mem := ⟨a.top,m.ids,m.bits⟩

theorem exactBits (v : Vector Bool a.q) (z : Config) (r : Answers a m v z) :
    z.m.bits = (RegionBank.collect a.row (SparseEval.read v) m.bits).bits := by
  obtain ⟨_,e,o⟩ := RegionBank.path a.row (SparseEval.read v) m.bits (a.row+1)
    (Nat.lt_succ_self _)
  unfold RegionBank.write at e o
  rw [Nat.succ_mul] at o
  funext j
  by_cases h : j < dest a ∨ dest a+a.q ≤ j
  · rw [r.2.2.2 j h,o j h]
  · let i : Fin a.q := ⟨j-dest a,by omega⟩
    have eq : j = dest a+i.val := by simp only [i]; omega
    exact (congrArg z.m.bits eq).trans ((r.2.2.1 i).trans
      ((e i).symm.trans (congrArg _ eq.symm)))

theorem exactStack (v : Vector Bool a.q) (z : Config) (r : Answers a m v z)
    (live : 0 < a.top) :
    stack a z.m = RegionStack.push (RegionStack.pop (stack a m)) a.row (SparseEval.read v) := by
  simp only [stack,RegionStack.push,RegionStack.pop,show a.top-1+1 = a.top by omega,
    r.2.1,exactBits a m v z r]

theorem reference (T : Fin a.q → Bool) (es : WorklistMap.Edges a.n)
    (cap : a.q ≤ a.n) (len : es.length = a.e) (input : EndpointBanks.Holds m.input es) :
    WordNext.applyIndex T (WordSolve.index m.input a.n a.e WordRegion.blank) a.n a.e =
      SparseNext.applyGraph T es cap := by
  rw [← len]
  exact WordNext.correct T es _ (WordSolve.layout es m.input WordRegion.store input).1 cap

end ATL.Complexity.NextResult
