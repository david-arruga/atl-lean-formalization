import ATL.Complexity.TemporalCopy

/-! Replace the consumed operands by the projected region. All earlier
rows and every other reference agree with the abstract stack update. -/
namespace ATL.Complexity.TemporalStore
open WordISA WordPath IndexMemory TemporalPorts
variable (a : Args) (m : Mem) (player : Bool) {B : Nat}
open TemporalCopy

def result : RegionBank.Mem := ⟨slot a player+1,m.ids,m.bits⟩
def lower : RegionBank.Mem := ⟨slot a player,m.ids,m.bits⟩

theorem path (h : Valid a m player B) (t : Fin a.q → Bool) (ok : Matches a m t) :
    ∃ z, Path (cpu a player) B ⟨.first,regs a m player,m⟩ (6*a.q+3) z ∧
      (cpu a player).halt z = true ∧ result a z.m player =
        RegionStack.push (lower a m player) a.row (fun i => flip player (t i)) := by
  obtain ⟨f,b,k,j,_,v,o,p⟩ := loop a m player t h ok a.q (Nat.le_refl _)
  have size := h.space
  have l : a.q ≤ B := by omega
  have r : f.j ≤ B := by rw [j,slot]; have := h.depth; have := h.row; omega
  have post : Path (cpu a player) B ⟨.test,f,{m with bits := b}⟩ 2
      ⟨.done,f,{m with bits := b,ids := put m.ids f.j a.row}⟩ := by
    refine .step rfl ⟨show f.i ≤ B by omega,l⟩ ?_
    have e : (cpu a player).tick ⟨.test,f,{m with bits := b}⟩ =
        ⟨if f.i < a.q then .mark else .install,f,{m with bits := b}⟩ := rfl
    rw [e,if_neg (by omega)]
    exact .step rfl ⟨r,h.row⟩ (.refl _)
  refine ⟨_,join (m := 2) (n := 6*a.q+1) p post,rfl,?_⟩
  have w : b = (RegionBank.collect a.row (fun i : Fin a.q => flip player (t i)) m.bits).bits := by
    obtain ⟨_,e,g⟩ := RegionBank.path a.row (fun i => flip player (t i)) m.bits
      (a.row+1) (Nat.lt_succ_self _)
    unfold RegionBank.write at e g
    rw [Nat.succ_mul] at g
    funext y
    by_cases c : y < dest a ∨ dest a+a.q ≤ y
    · exact (o y c).trans (g y c).symm
    · let i : Fin a.q := ⟨y-dest a,by omega⟩
      have eq : y = dest a+i.val := by simp only [i]; omega
      rw [eq,v i i.isLt]
      exact (e i).symm
  simp only [result,RegionStack.push,lower,j,w]

end ATL.Complexity.TemporalStore
