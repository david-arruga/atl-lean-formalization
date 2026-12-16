import ATL.Complexity.BooleanRow

/-! Return the logical stack height computed by the last instruction.
The output includes the entire bit bank and reference bank. -/
namespace ATL.Complexity.BooleanReturn
open WordISA WordPath IndexMemory BooleanCode
variable (a : Args) (m : Mem) (k : Kind) {B : Nat}

def start : State PC := ⟨.start,zero,m⟩
def output (z : State PC) : RegionBank.Mem := ⟨z.f.j,z.m.ids,z.m.bits⟩

theorem path (h : Valid a m k B) :
    ∃ n ≤ 9*a.q+11, ∃ z, Path (cpu a k) B (start m) n z ∧
      (cpu a k).halt z = true ∧ output z =
        RegionStack.push ⟨slot a k,m.ids,m.bits⟩ a.row (value a m k) := by
  obtain ⟨n,l,p⟩ := BooleanEntry.path a m k h
  obtain ⟨d,r,f,b,i,s,v,o,t⟩ := BooleanRow.loop a m k h a.q (Nat.le_refl _)
  have := h.row
  have := h.space
  have := h.depth
  have sl : f.j ≤ a.row := by rw [s.1,slot]; omega
  have q : a.q ≤ B := by omega
  have e : (cpu a k).tick ⟨.test,f,{m with bits := b}⟩ =
      ⟨.install,f,{m with bits := b}⟩ := by
    have l : ¬ f.i < a.q := by omega
    cases k <;> simp only [cpu,machine,tick,code,val,File.get,l,if_false]
  have z : Path (cpu a k) B ⟨.test,f,{m with bits := b}⟩ 3
      ⟨.done,{f with j := f.j+1},{m with bits := b,ids := put m.ids f.j a.row}⟩ := by
    refine .step rfl ⟨show f.i ≤ B by omega,q⟩ ?_
    rw [e]
    have j : f.j ≤ B := by omega
    exact .step rfl ⟨j,show a.row ≤ B by omega⟩
      (.step rfl ⟨j,show 1 ≤ B by omega,show f.j+1 ≤ B by omega⟩ (.refl _))
  refine ⟨n+d+3,by omega,_,join (join p t) z,rfl,?_⟩
  have eq : b = (RegionBank.collect a.row (value a m k) m.bits).bits := by
    obtain ⟨_,u,y⟩ := RegionBank.path a.row (value a m k) m.bits (a.row+1) (Nat.lt_succ_self _)
    unfold RegionBank.write at u y
    rw [Nat.succ_mul] at y
    funext j
    by_cases c : j < dest a ∨ dest a+a.q ≤ j
    · exact (o j c).trans (y j c).symm
    · let x : Fin a.q := ⟨j-dest a,by omega⟩
      have l : j = dest a+x.val := by simp only [x]; omega
      rw [l,v x x.isLt]
      exact (u x).symm
  simp only [output,RegionStack.push,s.1,eq]

end ATL.Complexity.BooleanReturn
