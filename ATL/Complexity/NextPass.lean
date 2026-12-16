import ATL.Complexity.FoldLift

/-! A pass is parameterised by its destination bank. Reading the
other bank is stable under every store of the current pass. -/
namespace ATL.Complexity.NextPass
open WordISA NextCode WordPath NextOperand IndexMemory
variable (a : Args) (m : Mem) (all : Bool)

def count := if all then a.n else a.q
def base (f : File) := if all then 0 else f.dst
def replace (b : Bank) : Mem := if all then {m with tmp := b} else {m with bits := b}
def initial := if all then m.tmp else m.bits

theorem start : replace m all (initial m all) = m := by cases all <;> rfl

theorem stable (t : Fin a.n → Bool) (x : Nat) (r : Reads a m all t x) (b : Bank) :
    Reads a (replace m all b) all t x := by
  cases all <;> exact r

theorem test (f : File) :
    (cpu a).tick ⟨.row all,f,m⟩ =
      ⟨if f.i < count a all then .init all else .endPass all,f,m⟩ := by cases all <;> rfl

theorem check (f : File) (B : Nat) (h : f.i ≤ B) (k : count a all ≤ B) :
    (cpu a).legal B ⟨.row all,f,m⟩ := by cases all <;> exact ⟨h,k⟩

variable {B : Nat}

theorem store (one : 1 ≤ B) (f : File) (room : f.dst+a.q ≤ B)
    (b : Bank) (x : Bool) (i : f.i < count a all) (size : count a all ≤ B) :
    ∃ d ≤ 3, ∃ g, g.i = f.i+1 ∧ IndexSimulation.Same f g ∧
      Path (cpu a) B ⟨.ret all,{f with v := x.toNat},replace m all b⟩ d
        ⟨.row all,g,replace m all (put b (base all f+f.i) x.toNat)⟩ := by
  have l : f.i ≤ B := by omega
  have e : f.i+1 ≤ B := by omega
  cases all with
  | true =>
    rw [base,if_pos rfl,Nat.zero_add]
    exact ⟨2,by decide,{f with i := f.i+1,v := x.toNat},rfl,⟨rfl,rfl⟩,
      .step rfl ⟨l,bit x one⟩ (.step rfl ⟨l,one,e⟩ (.refl _))⟩
  | false =>
    change f.i < a.q at i
    have ad : f.dst+f.i ≤ B := by omega
    exact ⟨3,by decide,{f with i := f.i+1,v := x.toNat,u := f.dst+f.i},rfl,⟨rfl,rfl⟩,
      .step rfl ⟨show f.dst ≤ B by omega,l,ad⟩
        (.step rfl ⟨ad,bit x one⟩ (.step rfl ⟨l,one,e⟩ (.refl _)))⟩

end ATL.Complexity.NextPass
