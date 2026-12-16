import ATL.Complexity.MenuBatch

/-! Inspect the opcodes, independently of the time recurrence.
One pending menu load follows each decrement. The active count
advances only after both stores have been issued. -/
namespace ATL.Complexity.MenuTraffic
open WordPath WordISA MenuCode

def loads : Ins PC → Nat
  | .load _ .link .. => 1
  | _ => 0

def stores : Ins PC → Nat
  | .save .head .. | .save .degree .. => 1
  | _ => 0

def pending : PC → Nat
  | .menu => 1
  | _ => 0

def credit : PC → Nat
  | .radix => 1
  | .advance => 2
  | _ => 0

def left (z : State PC) := z.f.i + pending z.pc
def sent (z : State PC) := 2*z.f.j + credit z.pc

def count (fee : Ins PC → Nat) : Nat → State PC → Nat
  | 0, _ => 0
  | n+1, z => fee (code z.pc) + count fee n (cpu.tick z)

def Good (z : State PC) := z.pc = .previous → 0 < z.f.i

theorem step (z : State PC) (h : Good z) :
    Good (cpu.tick z) ∧ left (cpu.tick z) + loads (code z.pc) = left z ∧
    sent z + stores (code z.pc) = sent (cpu.tick z) := by
  obtain ⟨pc,f,m⟩ := z
  cases pc <;>
    simp [Good,cpu,WordISA.machine,WordISA.tick,code,left,sent,loads,stores,File.set] at h ⊢
  all_goals first
    | (simp [pending,credit,eval,val,File.get] <;> omega)
    | (split <;> simp [pending,credit] <;> exact fun e => e)

theorem totals (n : Nat) (z : State PC) (h : Good z) :
    left (iterate cpu.tick n z) + count loads n z = left z ∧
    sent z + count stores n z = sent (iterate cpu.tick n z) := by
  induction n generalizing z with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    obtain ⟨a,b,c⟩ := step z h
    obtain ⟨d,e⟩ := ih _ a
    simp only [iterate,count]
    constructor <;> omega

theorem exactTransfers {k q p B : Nat} (d : SharedTable.Dense k q p) (s : Fin q)
    (m : Nat) (r : MenuBanks.Row) (kb : k ≤ B) (qb : q ≤ B)
    (bound : ∀ i : Fin k, d.menus[s.val][i.val].val ≤ B)
    (cap : m+d.targets[s.val].size ≤ B) :
    let z := start d s m r
    let n := MenuRow.time d s
    MenuClock.First cpu z n ∧ count loads n z = k ∧
      count stores n z = 2*(DenseMachine.row d s).size := by
  obtain ⟨w,h⟩ := MenuRow.path d s m r kb qb bound cap
  have t := totals (start d s m r) (by intro e; contradiction) (n := MenuRow.time d s)
  rw [WordPath.result h] at t
  exact ⟨MenuClock.of_path h rfl,by simpa [left,sent,start,atTest,finish,pending,
    credit,MenuBanks.overlay] using t⟩

end ATL.Complexity.MenuTraffic
