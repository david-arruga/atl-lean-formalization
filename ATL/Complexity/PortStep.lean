import ATL.Complexity.PortCursor
import ATL.Complexity.PortWork
import ATL.Complexity.ATSOrdinaryTracks

/-! A live transducer instruction takes exactly one parallel stack
instruction. Output bits are pushed, leaving reversal to a paid pass. -/
namespace ATL.Complexity.StackPort
open ATSStack ATSOracleTape Transducer
variable {n a : Nat} {w : List Bool}

abbrev Control (n a : Nat) := Fin n × Bool × Symbol a
abbrev Track (a : Nat) := Bool ⊕ Ordinary.Track a ⊕ Unit

def pack (q : Fin n) (x : Cursor) (z : Cells a) (o : List Bool) :
    State (Control n a) (Track a) Bool :=
  ⟨(q,x.mark,z.here),fun
    | .inl false => x.prev
    | .inl true => x.rest
    | .inr (.inl k) => Ordinary.stripe (if k.1 then z.right else z.left) k.2
    | .inr (.inr _) => o.reverse⟩

def send : Option Bool → Op Bool
  | none => .stay
  | some b => .push b

def neighbor (s : Symbol a) (l r : Symbol a) : Motion → Symbol a
  | .left => l
  | .right => r
  | .stay => s

def execute (d : Command n a) (mark : Bool) (l r : Option Bool)
    (empty : Bool) (u v : Symbol a) : Control n a × Edits (Track a) Bool :=
  let c := Cursor.slide mark l r d.inputMove
  let m := Work.clamp empty d.workMove
  ((d.target,c.1,neighbor d.write u v m),fun
    | .inl false => c.2.1
    | .inl true => c.2.2
    | .inr (.inl k) => Ordinary.editAt d.write m k
    | .inr (.inr _) => send d.emit)

def program (T : Transducer n a) : Program (Control n a) (Track a) Bool where
  start := (T.start,true,.blank)
  answer q := if T.halt q.1 then some true else none
  input _ := none
  instruction q c :=
    let col := fun k => c (.inr (.inl k))
    let l := c (.inl false)
    let r := c (.inl true)
    let d := T.transition q.1 (Cursor.symbol q.2.1 r) q.2.2
    execute d q.2.1 l r (col (false,none)).isNone
      (Ordinary.topsAt col false) (Ordinary.topsAt col true)

theorem write (o : List Bool) (b : Option Bool) :
    (send b).act o.reverse = (o ++ b.toList).reverse := by
  cases b <;> simp [send,Op.act]

theorem stripes (z : Cells a) (s : Symbol a) (m : Motion) (k : Ordinary.Track a) :
    (Ordinary.editAt s m k).act
      (Ordinary.stripe (if k.1 then z.right else z.left) k.2) =
    Ordinary.stripe (if k.1 then (z.shift s m).right else (z.shift s m).left) k.2 := by
  cases m <;> cases b : k.1 <;>
    simp [Ordinary.editAt,Op.act,b,Ordinary.stripe,List.map_tail,Cells.shift]

theorem effect (q : Fin n) (x : Cursor) (z : Cells a) (o : List Bool) (d : Command n a) :
    let cmd := execute d x.mark x.prev.head? x.rest.head? z.left.isEmpty
      (Cells.atDepth z.left 0) (Cells.atDepth z.right 0)
    State.mk cmd.1 (edit cmd.2 (pack q x z o).stacks) =
      pack d.target (x.next d.inputMove) (z.shift d.write (Work.clamp z.left.isEmpty d.workMove))
        (o ++ d.emit.toList) := by
  dsimp only [execute,pack,Cursor.next]
  congr 1
  · cases Work.clamp z.left.isEmpty d.workMove <;> rfl
  · funext k
    rcases k with (_|_) | k | u
    · rfl
    · rfl
    · exact stripes z _ _ k
    · exact write o _

theorem step (T : Transducer n a) (c : Internal n a w)
    (x : Cursor) (z : Cells a) (o : List Bool)
    (hx : Cursor.Valid w c.input x) (hz : Work.Valid c.head c.tape z)
    (live : T.halt c.control = false) :
    ∃ y u, Cursor.Valid w (T.tick c).1.input y ∧
      Work.Valid (T.tick c).1.head (T.tick c).1.tape u ∧
      (program T).tick (pack c.control x z o) =
        pack (T.tick c).1.control y u (o ++ (T.tick c).2.toList) := by
  simp only [Transducer.tick,live,Bool.false_eq_true,if_false]
  refine ⟨_,_,Cursor.advance hx _,Work.advance hz _ _,?_⟩
  let col := fun k : Ordinary.Track a => tops (pack c.control x z o).stacks (.inr (.inl k))
  have l : Ordinary.topsAt col false = Cells.atDepth z.left 0 := Ordinary.read _
  have r : Ordinary.topsAt col true = Cells.atDepth z.right 0 := Ordinary.read _
  have e : (col (false,none)).isNone = z.left.isEmpty := by
    change (Ordinary.stripe z.left none).head?.isNone = _
    cases z.left <;> rfl
  unfold col at l r e
  simp only [Program.tick,program,show (pack c.control x z o).control =
    (c.control,x.mark,z.here) from rfl,live,Bool.false_eq_true,if_false]
  have a : T.transition c.control (Cursor.symbol x.mark x.rest.head?) z.here =
      T.transition c.control (Transducer.read w c.input) (c.tape c.head) := by
    rw [Cursor.scanned hx,Work.current hz]
  simp only [show tops (pack c.control x z o).stacks (.inl false) = x.prev.head? from rfl,
    show tops (pack c.control x z o).stacks (.inl true) = x.rest.head? from rfl,a,l,r,e]
  exact effect c.control x z o (T.transition c.control (Transducer.read w c.input) (c.tape c.head))

end ATL.Complexity.StackPort
