import ATL.Complexity.LabelBank

/-! The atom operand occupies the e argument. The n argument is
the row width. Scratch register h is reused for the output position
after the load, so the two programs agree at the next loop test. -/
namespace ATL.Complexity.LabelCode
open WordISA IndexMemory
open BooleanCode (PC)

def code : PC → Ins PC
  | .label => .calc .h .mul (.reg .i) .n .addr
  | .addr => .calc .h .add (.reg .h) .e .read
  | .read => .load .v .key (.reg .h) .offset
  | pc => BooleanCode.code .atom pc

def args (q p a : Nat) (s : RegionProgram.State) : Args :=
  ⟨p,a,q,s.mem.top,s.row⟩

def cpu (flat : Bool) (q p a : Nat) (s : RegionProgram.State) :=
  if flat then WordISA.machine (args q p a s) code
  else BooleanCode.cpu (BooleanDispatch.args q s) .atom

def memory (s : RegionProgram.State) (b : Bank) : Mem :=
  ⟨⟨b,WordRegion.zero⟩,WordRegion.blank,s.mem.ids,s.mem.bits,WordRegion.zero⟩

def start (s : RegionProgram.State) (b : Bank) := BooleanReturn.start (memory s b)

def position (flat : Bool) (p a i : Nat) :=
  if flat then LabelBank.addr p i a else i

def width (flat : Bool) := if flat then 7 else 5
def time (flat : Bool) (q : Nat) := width flat*q+6

structure Ready (flat : Bool) (q p a : Nat) (s : RegionProgram.State)
    (b : Bank) (f : Fin q → Bool) (B : Nat) : Prop where
  live : a < p
  depth : s.mem.top ≤ s.row
  row : s.row+1 ≤ B
  space : s.row*q+q ≤ B
  labels : flat = true → q*p ≤ B
  load : ∀ i : Fin q, b (position flat p a i.val) = (f i).toNat

def regs (s : RegionProgram.State) (q i v h : Nat) : File :=
  ⟨i,s.mem.top,0,v,h,0,s.row*q⟩

def test (s : RegionProgram.State) (b : Bank) (q i v h : Nat) (r : Bank) : State PC :=
  ⟨.test,regs s q i v h,{memory s b with bits := r}⟩

end ATL.Complexity.LabelCode
