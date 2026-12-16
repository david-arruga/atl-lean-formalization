import ATL.Complexity.WordISA

/-! Depth-first prefix traversal. The directory uses zero-based addresses.
Frame banks use the positive height. Only live registers are constrained
by the representation at a block boundary. -/
namespace ATL.Complexity.WalkCode
open WordISA
variable {q : Nat} (d : PrefixMachine.Config q)

inductive PC where
  | down | init | high | vertex | first | proposal | second | target | last | advance | consume
  | loop | radix | test | rank | digit | player | mask | select | scale | add | descend
  | up | parent | restore | recover | next | done

def code (keep : Bool) : PC → Ins PC
  | .down => .lt .zero (.reg .i) .init .high
  | .init => .calc .u .add .zero .zero .loop
  | .high => .calc .src .add .n (.reg .v) .vertex
  | .vertex => .calc .dst .add .e (.reg .j) .first
  | .first => .save .key (.reg .src) .row .proposal
  | .proposal => .save .value (.reg .src) (.reg .dst) .second
  | .second => .save .key (.reg .v) (.reg .dst) .target
  | .target => if keep then .load .src .item (.reg .h) .last
      else .calc .src .add .row .zero .last
  | .last => .save .value (.reg .v) (.reg .src) .advance
  | .advance => .calc .h .add (.reg .h) .one .consume
  | .consume => .calc .v .sub (.reg .v) .one .up
  | .loop => .calc .dst .sub (.reg .i) .one .radix
  | .radix => .load .src .degree (.reg .dst) .test
  | .test => .lt (.reg .u) (.reg .src) .rank .up
  | .rank => .save .ids (.reg .i) (.reg .j) .digit
  | .digit => .save .bits (.reg .i) (.reg .u) .player
  | .player => .load .dst .head (.reg .dst) .mask
  | .mask => .load .dst .link (.reg .dst) .select
  | .select => .lt .zero (.reg .dst) .scale .descend
  | .scale => .calc .j .mul (.reg .j) (.reg .src) .add
  | .add => .calc .j .add (.reg .j) (.reg .u) .descend
  | .descend => .calc .i .sub (.reg .i) .one .down
  | .up => .lt (.reg .i) .top .parent .done
  | .parent => .calc .i .add (.reg .i) .one .restore
  | .restore => .load .j .ids (.reg .i) .recover
  | .recover => .load .u .bits (.reg .i) .next
  | .next => .calc .u .add (.reg .u) .one .loop
  | .done => .stop

def ports : IndexMemory.Rows :=
  ⟨fun j => (d.dir (j+1)).player,fun j => (d.dir (j+1)).radix,
   fun j => (d.mask j).toNat,fun j => (d.row.ys[j]?.getD d.row.src).val⟩

def args : Args := ⟨d.row.m,d.row.base,q,d.height,d.row.src.val⟩
def cpu := WordISA.machine (args d) (code d.row.keep)

def memory (t : PrefixMachine.Stack) (s : EndpointLeaf.Sink) : Mem :=
  ⟨s.c.mem,ports d,fun j => (t j).1,fun j => (t j).2,fun _ => 0⟩

def encode (z : PrefixMachine.State) (r : File) : State PC :=
  let f := {r with v := z.s.c.left, h := z.s.pos}
  let m := memory d z.t z.s
  match z.pc with
  | .down n b => ⟨.down,{f with i := n,j := b},m⟩
  | .loop n b i => ⟨.loop,{f with i := n,j := b,u := i},m⟩
  | .up n => ⟨.up,{f with i := n},m⟩
  | .done => ⟨.done,f,m⟩

theorem frame (t : PrefixMachine.Stack) (s : EndpointLeaf.Sink) (n b i : Nat) :
    ((memory d t s).store .ids n b).store .bits n i =
      memory d (PrefixMachine.save t n b i) s := by
  simp only [Mem.store,Mem.bank,memory,Mem.mk.injEq,true_and,and_true]
  constructor <;> funext j <;> by_cases e : j = n <;>
    simp [IndexMemory.put,PrefixMachine.save,e]

end ATL.Complexity.WalkCode
