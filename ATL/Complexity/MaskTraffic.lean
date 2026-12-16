import ATL.Complexity.TreeSeparation

/-! Count transfers on the mask-copy program. Credits distinguish
a pending store from a completed store before incrementing i. -/
namespace ATL.Complexity.MaskTraffic
open WordISA WordPath MaskWords

def loads : Ins PC → Nat
  | .load _ .link .. => 1
  | _ => 0

def stores : Ins PC → Nat
  | .save .tmp .. => 1
  | _ => 0

def readCredit : PC → Nat
  | .write | .advance => 1
  | _ => 0

def writeCredit : PC → Nat
  | .advance => 1
  | _ => 0

def sent (v : State PC) := v.f.i+writeCredit v.pc
def seen (v : State PC) := v.f.i+readCredit v.pc

variable (k : Nat)

def count (fee : Ins PC → Nat) : Nat → State PC → Nat
  | 0, _ => 0
  | n+1, z => fee (code z.pc) + count fee n ((cpu k).tick z)

theorem step (z : State PC) :
    seen z + loads (code z.pc) = seen ((cpu k).tick z) ∧
    sent z + stores (code z.pc) = sent ((cpu k).tick z) := by
  obtain ⟨pc,f,m⟩ := z
  cases pc <;>
    simp [cpu,WordISA.machine,WordISA.tick,code,seen,sent,loads,stores,File.set]
  all_goals first
    | (simp [readCredit,writeCredit,eval,val,File.get] <;> omega)
    | (split <;> simp [readCredit,writeCredit])

theorem totals (n : Nat) (z : State PC) :
    seen z + count k loads n z = seen (iterate (cpu k).tick n z) ∧
    sent z + count k stores n z = sent (iterate (cpu k).tick n z) := by
  induction n generalizing z with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    simp only [count,iterate,← Nat.add_assoc,(step k z).1,(step k z).2]
    exact ih _

theorem exactTransfers (c : Vector Bool k) (v : IndexMemory.Bank) :
    let z := start c v
    MenuClock.First (cpu k) z (4*k+1) ∧
    count k loads (4*k+1) z = k ∧ count k stores (4*k+1) z = k := by
  obtain ⟨u,h⟩ := full c v (Nat.le_refl _)
  have e := totals k (4*k+1) (start c v)
  rw [WordPath.result h] at e
  exact ⟨MenuClock.of_path h rfl,by simpa [start,zero,seen,sent,readCredit,writeCredit] using e⟩

end ATL.Complexity.MaskTraffic
