import ATL.Complexity.GuardCode

/-! Advance the state number and the first free proposal vertex.
The width is retained across the walk in the caller. -/
namespace ATL.Complexity.RowExit
open WordISA WordPath

inductive PC where
  | source | offset | done

def code : PC → Ins PC
  | .source => .calc .i .add .row .one .offset
  | .offset => .calc .j .add .e (.reg .u) .done
  | .done => .stop

def cpu (i b : Nat) := WordISA.machine ⟨0,b,0,0,i⟩ code
def init (w : Nat) (m : Mem) : State PC := ⟨.source,{zero with u := w},m⟩

theorem path {i b w B : Nat} (m : Mem) (h : i+1 ≤ B) (l : b+w ≤ B) :
    Path (cpu i b) B (init w m) 2 ⟨.done,{zero with i := i+1,j := b+w,u := w},m⟩ :=
  .step rfl ⟨show i ≤ B by omega,show 1 ≤ B by omega,h⟩
    (.step rfl ⟨show b ≤ B by omega,show w ≤ B by omega,l⟩ (.refl _))

end ATL.Complexity.RowExit
