import ATL.Encoding.ArrivalMenuTranslation

/-! A fixed number of binary stacks. Instructions can inspect only
top symbols. No instruction reads a length, copies a stack, clears
a stack or moves an unbounded payload. -/
namespace ATL.Encoding.Listed.Forward.Stack

structure Bank (α : Type) where
  menu : α
  left : α
  right : α
  width : α
  spent : α
  player : α
  usedPlayer : α
  action : α
  usedAction : α
  size : α
  pending : α
  bits : α
  dst : α
  hits : α
  out : α
  deriving Repr, DecidableEq

def uniform (x : α) : Bank α := ⟨x,x,x,x,x,x,x,x,x,x,x,x,x,x,x⟩

def top (s : Bank Word) : Bank (Option Bool) :=
  ⟨s.menu.head?,
   s.left.head?,
   s.right.head?,
   s.width.head?,
   s.spent.head?,
   s.player.head?,
   s.usedPlayer.head?,
   s.action.head?,
   s.usedAction.head?,
   s.size.head?,
   s.pending.head?,
   s.bits.head?,
   s.dst.head?,
   s.hits.head?,
   s.out.head?⟩

inductive Op where
  | keep
  | pop
  | push (bit : Bool)
  deriving Repr, DecidableEq

def update : Op → Word → Word
  | .keep,s => s
  | .pop,s => s.tail
  | .push b,s => b::s

def applyOps (s : Bank Word) (cmd : Bank Op) : Bank Word :=
  ⟨update cmd.menu s.menu,
   update cmd.left s.left,
   update cmd.right s.right,
   update cmd.width s.width,
   update cmd.spent s.spent,
   update cmd.player s.player,
   update cmd.usedPlayer s.usedPlayer,
   update cmd.action s.action,
   update cmd.usedAction s.usedAction,
   update cmd.size s.size,
   update cmd.pending s.pending,
   update cmd.bits s.bits,
   update cmd.dst s.dst,
   update cmd.hits s.hits,
   update cmd.out s.out⟩

inductive Mode where
  | load | ask | header | body | tag | reset | rewind | finish
  | turn | count | send | done | fault
  deriving Repr, DecidableEq

structure CPU where
  mode : Mode
  flag : Option Bool := none
  deriving Repr, DecidableEq

structure Config where
  cpu : CPU
  store : Bank Word
  deriving Repr, DecidableEq

abbrev Rule := CPU → Bank (Option Bool) → CPU × Bank Op

def tick (rule : Rule) (x : Config) : Config :=
  let r := rule x.cpu (top x.store)
  ⟨r.1,applyOps x.store r.2⟩

def run (rule : Rule) : Nat → Config → Config
  | 0,x => x
  | n+1,x => run rule n (tick rule x)

theorem local_change (cmd : Op) (s : Word) :
    (update cmd s).length ≤ s.length + 1 ∧ s.length ≤ (update cmd s).length + 1 := by
  cases cmd <;> cases s <;> simp [update] <;> omega

theorem locality (r : Rule) (x y : Config) (c : x.cpu = y.cpu)
    (t : top x.store = top y.store) :
    (tick r x).cpu = (tick r y).cpu ∧
    ∃ cmd, (tick r x).store = applyOps x.store cmd ∧ (tick r y).store = applyOps y.store cmd := by
  simp only [tick,c,t]
  exact ⟨trivial,_,rfl,rfl⟩

end ATL.Encoding.Listed.Forward.Stack
