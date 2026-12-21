import ATL.Encoding.ArrivalPreambleJoin

/-! Reuse the thirty directory tapes. The core bank is free during setup.
The reference tape will receive the entire prefix before the first row. -/
namespace ATL.Encoding.Listed.Forward.Engine
open Stack

structure Deck (α : Type) where
  aux : Feed.Aux α
  data : RowMachine.Deck α
  deriving Repr, DecidableEq

def read (d : Deck Word) : Deck (Option Bool) :=
  ⟨Feed.topAux d.aux,RowMachine.read d.data⟩

def issue (d : Deck Word) (z : Deck Op) : Deck Word :=
  ⟨Feed.applyAux d.aux z.aux,RowMachine.issue d.data z.data⟩

def waitOp : Deck Op := ⟨Feed.idleAux,RowMachine.waitOp⟩

def pilot (f : Bank α) (e : α) : Deck α :=
  ⟨⟨f.right,f.out,f.menu,f.usedPlayer,f.player,f.width,f.spent,f.usedAction,f.action,f.size⟩,
    ⟨{ uniform e with left := f.left, menu := f.bits, width := f.dst },e,e,e,f.hits,f.pending⟩⟩

def unpilot (d : Deck α) : Bank α :=
  let a := d.aux
  let c := d.data.core
  ⟨a.rows,c.left,a.input,a.width,a.used,a.agents,a.mask,a.temp,a.product,a.acc,
    d.data.result,c.menu,c.width,d.data.field,a.refs⟩

def prime (f : Bank α) (l o q d e : α) : Deck α :=
  ⟨⟨f.right,o,f.menu,f.usedPlayer,f.player,f.width,f.spent,f.usedAction,f.left,f.size⟩,
    ⟨{ uniform e with left := l, menu := q, width := d, bits := f.bits },
      f.dst,f.action,f.out,f.hits,f.pending⟩⟩

def unprime (d : Deck α) : Bank α :=
  let a := d.aux
  let b := d.data
  ⟨a.rows,a.temp,a.input,a.width,a.used,a.agents,a.mask,b.address,a.product,a.acc,
    b.result,b.core.bits,b.labels,b.field,b.copy⟩

def preamble (f : Bank α) (i n k p d a e : α) : Deck α :=
  ⟨⟨i,f.out,n,p,k,d,e,e,e,e⟩,⟨{ f with hits := e, out := e },e,a,e,f.hits,e⟩⟩

def unpreamble (d : Deck α) : Bank α :=
  { d.data.core with hits := d.data.field, out := d.aux.refs }

theorem projections (f : Bank α) (e : α) :
    unpilot (pilot f e) = f ∧ unprime (prime f e e e e e) = f ∧
    unpreamble (preamble f e e e e e e e) = f := ⟨rfl,rfl,rfl⟩

end ATL.Encoding.Listed.Forward.Engine
