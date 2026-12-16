import ATL.Complexity.NextRoot

/-! Copy the unique live root row to a separate output bank.
The source is computed once from stack slot zero. -/
namespace ATL.Complexity.RootCopy
open WordISA WordPath IndexMemory

inductive PC where
  | start | scale | init | test | addr | read | store | inc | done

def code : PC → Ins PC
  | .start => .load .src .ids .zero .scale
  | .scale => .calc .src .mul (.reg .src) .q .init
  | .init => .calc .i .add .zero .zero .test
  | .test => .lt (.reg .i) .q .addr .done
  | .addr => .calc .u .add (.reg .src) (.reg .i) .read
  | .read => .load .v .bits (.reg .u) .store
  | .store => .save .tmp (.reg .i) (.reg .v) .inc
  | .inc => .calc .i .add (.reg .i) .one .test
  | .done => .stop

def args (q : Nat) : Args := ⟨0,0,q,0,0⟩
abbrev cpu (q : Nat) := machine (args q) code

def memory (v : RegionBank.Mem) (w : Bank) : Mem :=
  ⟨⟨WordRegion.zero,WordRegion.zero⟩,WordRegion.blank,v.ids,v.bits,w⟩

def init (v : RegionBank.Mem) (w : Bank) : State PC := ⟨.start,zero,memory v w⟩

variable (q : Nat) (v : RegionBank.Mem) {B : Nat}

def base := v.ids 0*q

theorem single (w : Bank) (f : File) (src : f.src = base q v)
    (lt : f.i < q) (cap : base q v+q ≤ B) (ok : v.bits (base q v+f.i) ≤ B) :
    ∃ g, g.i = f.i+1 ∧ g.src = base q v ∧
      Path (cpu q) B ⟨.test,f,memory v w⟩ 5
        ⟨.test,g,memory v (put w f.i (v.bits (base q v+f.i)))⟩ := by
  let j := f.src+f.i
  have x : j ≤ B := by unfold j; omega
  have e : (cpu q).tick ⟨.test,f,memory v w⟩ = ⟨.addr,f,memory v w⟩ := by
    change (⟨if f.i < q then PC.addr else PC.done,f,memory v w⟩ : State PC) = _
    rw [if_pos lt]
  rw [← src] at ok ⊢
  have l : f.i ≤ B := by omega
  refine ⟨{f with u := j,v := v.bits j,i := f.i+1},rfl,rfl,
    .step rfl ⟨l,show q ≤ B by omega⟩ ?_⟩
  rw [e]
  exact .step rfl ⟨show f.src ≤ B by omega,l,x⟩
    (.step rfl ⟨x,ok⟩ (.step rfl ⟨l,ok⟩
      (.step rfl ⟨l,show 1 ≤ B by omega,show f.i+1 ≤ B by omega⟩ (.refl _))))

theorem start (w : Bank) (idx : v.ids 0 ≤ B) (cap : base q v+q ≤ B) :
    Path (cpu q) B (init v w) 3
      ⟨.test,{zero with src := base q v},memory v w⟩ :=
  .step rfl ⟨Nat.zero_le _,idx⟩ (.step rfl ⟨idx,show q ≤ B by omega,show base q v ≤ B by omega⟩
    (.step rfl ⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩ (.refl _)))

end ATL.Complexity.RootCopy
