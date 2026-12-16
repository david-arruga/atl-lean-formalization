import ATL.Complexity.DualLayout

/-! Primitive counter code. The key port supplies outgoing degrees
and the value port supplies child bits. The four row ports address
incoming occurrences. The last three ports hold marks, pending counts
and the stack. The row argument is the absolute child base. -/
namespace ATL.Complexity.WorkCode
open WordISA IndexMemory IndexBuild PendingStack

inductive PC where
  | start | init | dec | clear | degree | pending | slot | seed | full
  | pop | read | drop | seen | fresh | original | addr | goal | test
  | someLeft | total | less | allLeft | noneLeft
  | mark | head | reserve | grow | copy
  | send | item | left | decrease | save | push | down | link | done

def owner (any : Bool) : PC := if any then .someLeft else .allLeft

def code (player : Bool) : PC → Ins PC
  | .start => .calc .i .add .n .zero .init
  | .init => .lt .zero (.reg .i) .dec .full
  | .dec => .calc .i .sub (.reg .i) .one .clear
  | .clear => .save .ids (.reg .i) .zero .degree
  | .degree => .load .h .key (.reg .i) .pending
  | .pending => .save .bits (.reg .i) (.reg .h) .slot
  | .slot => .calc .u .sub .n (.reg .i) .seed
  | .seed => .save .tmp (.reg .u) (.reg .i) .init
  | .full => .calc .i .add .n .zero .pop
  | .pop => .lt .zero (.reg .i) .read .done
  | .read => .load .u .tmp (.reg .i) .drop
  | .drop => .calc .i .sub (.reg .i) .one .seen
  | .seen => .load .h .ids (.reg .u) .fresh
  | .fresh => .lt .zero (.reg .h) .pop .original
  | .original => .lt (.reg .u) .q .addr (owner player)
  | .addr => .calc .h .add .row (.reg .u) .goal
  | .goal => .load .h .value (.reg .h) .test
  | .test => if player then .lt (.reg .h) .one .mark (owner false)
      else .lt .zero (.reg .h) .mark (owner true)
  | .someLeft => .load .h .bits (.reg .u) .total
  | .total => .load .dst .key (.reg .u) .less
  | .less => .lt (.reg .h) (.reg .dst) .mark .pop
  | .allLeft => .load .h .bits (.reg .u) .noneLeft
  | .noneLeft => .lt .zero (.reg .h) .pop .mark
  | .mark => .save .ids (.reg .u) .one .head
  | .head => .load .j .head (.reg .u) .reserve
  | .reserve => .load .h .degree (.reg .u) .grow
  | .grow => .calc .i .add (.reg .i) (.reg .h) .copy
  | .copy => .calc .v .add (.reg .i) .zero .send
  | .send => .lt .zero (.reg .j) .item .pop
  | .item => .load .u .item (.reg .j) .left
  | .left => .load .h .bits (.reg .u) .decrease
  | .decrease => .calc .h .sub (.reg .h) .one .save
  | .save => .save .bits (.reg .u) (.reg .h) .push
  | .push => .save .tmp (.reg .v) (.reg .u) .down
  | .down => .calc .v .sub (.reg .v) .one .link
  | .link => .load .j .link (.reg .j) .send
  | .done => .stop

abbrev cpu (a : Args) (player : Bool) := machine a (code player)
abbrev Config := State PC
def memory (g : Store) (child : Bank) (w : Work) : Mem :=
  ⟨⟨g.out.degree,child⟩,g.incoming,w.seen,w.pending,w.stack⟩

def work (m : Mem) : Work := ⟨m.ids,m.bits,m.tmp⟩

def encode (g : Store) (child : Bank) (s : CounterKernel.State) (f : File) : Config :=
  let m := memory g child s.w
  match s.pc with
  | .init i => ⟨.init,{f with i := i},m⟩
  | .pop i => ⟨.pop,{f with i := i},m⟩
  | .sendRow j v i => ⟨.send,{f with i := i,j := j,v := v},m⟩
  | .done => ⟨.done,f,m⟩

def goal {q : Nat} (player : Bool) (t : Fin q → Bool) (i : Fin q) :=
  if player then !t i else t i

def model (a : Args) (g : Store) (player : Bool) (t : Fin a.q → Bool) :=
  CounterKernel.machine (n := a.n) g (SparseSolve.owner a.q player)
    (SparseSolve.target (goal player t))

structure Ready (a : Args) (child : Bank) (t : Fin a.q → Bool) (B : Nat) : Prop where
  one : 1 ≤ B
  cap : a.q ≤ a.n
  space : a.row+a.q ≤ B
  bits : ∀ i : Fin a.q, child (a.row+i.val) = (t i).toNat

theorem restore (g : Store) (child : Bank) (w : Work) :
    work (memory g child w) = w := rfl

end ATL.Complexity.WorkCode
