import ATL.Complexity.StrategicJob

/-! The key port supplies the selected label column for an atom.
A column view refers to the existing table. Negation reads one child
and disjunction reads two. All three write a fresh row. -/
namespace ATL.Complexity.BooleanCode
open WordISA WordPath IndexMemory
inductive Kind where
  | atom | neg | disj

inductive PC where
  | start | lookup | scale | second | other | product | dest | init
  | test | label | addr | read | neg | lower | right | either
  | offset | save | inc | install | height | done

def code (k : Kind) : PC → Ins PC
  | .start => match k with
    | .atom => .calc .j .add .top .zero .dest
    | _ => .calc .j .sub .top .one .lookup
  | .lookup => .load .src .ids (.reg .j) .scale
  | .scale => .calc .src .mul (.reg .src) .q (match k with | .disj => .second | _ => .dest)
  | .second => .calc .j .sub (.reg .j) .one .other
  | .other => .load .u .ids (.reg .j) .product
  | .product => .calc .u .mul (.reg .u) .q .dest
  | .dest => .calc .dst .mul .row .q .init
  | .init => .calc .i .add .zero .zero .test
  | .test => .lt (.reg .i) .q (match k with | .atom => .label | _ => .addr) .install
  | .label => .load .v .key (.reg .i) .offset
  | .addr => .calc .h .add (.reg .src) (.reg .i) .read
  | .read => .load .h .bits (.reg .h) (match k with | .neg => .neg | _ => .lower)
  | .neg => .calc .v .sub .one (.reg .h) .offset
  | .lower => .calc .v .add (.reg .u) (.reg .i) .right
  | .right => .load .v .bits (.reg .v) .either
  | .either => .calc .v .either (.reg .h) (.reg .v) .offset
  | .offset => .calc .h .add (.reg .dst) (.reg .i) .save
  | .save => .save .bits (.reg .h) (.reg .v) .inc
  | .inc => .calc .i .add (.reg .i) .one .test
  | .install => .save .ids (.reg .j) .row .height
  | .height => .calc .j .add (.reg .j) .one .done
  | .done => .stop

abbrev cpu (a : Args) (k : Kind) := machine a (code k)
def arity : Kind → Nat
  | .atom => 0
  | .neg => 1
  | .disj => 2

variable (a : Args) (m : Mem) (k : Kind)
def offset (i : Nat) := m.ids (a.top-i)*a.q
def dest := a.row*a.q
def slot := a.top-arity k
def value (i : Fin a.q) : Bool :=
  match k with
  | .atom => m.input.keys i.val == 1
  | .neg => !(m.bits (offset a m 1+i.val) == 1)
  | .disj => m.bits (offset a m 1+i.val) == 1 || m.bits (offset a m 2+i.val) == 1

structure Valid (B : Nat) : Prop where
  live : arity k ≤ a.top
  depth : a.top ≤ a.row
  row : a.row+1 ≤ B
  space : dest a+a.q ≤ B
  refs : ∀ j, j < a.top → m.ids j < a.row
  bits : ∀ j, j < dest a → m.bits j ≤ 1
  label : ∀ i, i < a.q → m.input.keys i ≤ 1

def regs : File :=
  ⟨0,slot a k,match k with | .disj => offset a m 2 | _ => 0,0,0,
    match k with | .atom => 0 | _ => offset a m 1,dest a⟩

def same (f : File) := f.j = slot a k ∧ f.u = (regs a m k).u ∧
  f.src = (regs a m k).src ∧ f.dst = dest a

theorem earlier {B : Nat} (h : Valid a m k B) (i : Nat) (l : 0 < i) (hi : i ≤ arity k) :
    offset a m i+a.q ≤ dest a := by
  have := h.live
  have e := Nat.mul_le_mul_right a.q (h.refs (a.top-i) (by omega))
  rw [Nat.succ_mul] at e
  exact e

end ATL.Complexity.BooleanCode
