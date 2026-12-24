import ATL.Encoding.ArrivalCommonRadixLabels

/-! Compare the actual tape contents, including arbitrary continuations.
Row traversal, inline scheduling and inline literals remain functional.
Labels, the shared choice and individual inline requests use physical tapes. -/
namespace ATL.Checks.ArrivalCommonRadixRequest
open Encoding Encoding.Listed Encoding.Listed.Forward Common Restricted
open Wire.Pull.Project.Expand

def sample (k n : Nat) : Bare.Game where
  players := ⟨k+1,by omega⟩
  atoms := ⟨2,by decide⟩
  states := ⟨2,by decide⟩
  start := ⟨1,by decide⟩
  rows s := {
    labels := #v[s.val == 1,s.val == 0]
    menus := fun a => ⟨1 + ((n / (3^a.val) + s.val) % 3),by omega⟩
    next := fun _ => s
  }

def observe (t : Physical.Tape) : Word :=
  (List.range t.head.toNat).map fun i => (t.cells (t.head-Int.ofNat i)).getD false

def agrees (t : Physical.Tape) (w : Word) : Bool :=
  t.head == (w.length : Int) && t.cells 0 == none && t.cells (t.head+1) == none &&
    (List.range w.length).all fun j => t.cells (t.head-Int.ofNat j) == w[j]?

variable (x : GameInput) (s : State x) (u v : Word)

def test (a : Player x) (i : Act x s a) : Bool :=
  let init := Select.initial x s a i u v
  let z := Local.install init
  let t := 2*Select.steps (Setup.args x s a i)
  let last := Local.after Select.prog (t-1) z
  let stop := Local.pulse Select.prog last
  !Local.stopped Select.prog last.phase && Local.stopped Select.prog stop.phase &&
    agrees stop.tapes.menu (Select.input x s u) &&
    agrees stop.tapes.dst (RadixRow.code (.cell (RadixRow.request x s a i)) ++ v)

def tapeCode : RadixRow.Command → Word
  | .copy b => [false,b]
  | .cell r =>
    let init := Select.start (Select.input x s u) x.players.val r.p.pre.length r.p.index
      (Direct.base x s) x.game.copies.length []
    observe (Local.after Select.prog (2*Select.steps r.p) (Local.install init)).tapes.dst

def tapeRow (tail : Word) : Word :=
  let v' := ((List.finRange x.players.val).flatMap (RadixRow.menu x s)).flatMap
    (tapeCode x s tail)
  let t := 2*Labels.steps (x.rows s).menus x.atoms.val (Direct.base x s) x.game.copies.length
  let z := Labels.boot ((x.rows s).bits ++ tail) x.atoms.val x.players.val (Direct.base x s)
    x.game.copies.length [] v'
  observe (Local.after Labels.prog t (Local.install z)).tapes.dst

def compare (g : Bare.Game) (tail : Word) : Bool :=
  let z := Bare.attach g
  let l := List.finRange z.states.val
  let w := l.flatMap fun r => tapeRow z r (Source.later z (l.drop (r.val+1)) tail)
  Source.extract (Bare.bits g ++ tail) == some (w,tail) &&
    l.all fun r => (List.finRange z.players.val).all fun a =>
      (List.finRange (z.game.moveCount r a)).all fun i => test z r tail [false,true] a i

set_option maxHeartbeats 0 in
#guard (List.range 3).all fun n => compare (sample 0 n) []

set_option maxHeartbeats 0 in
#guard (List.range 27).all fun n => compare (sample 2 n) (putHeader n [false,true])

#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Select.request
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Select.ledger
end ATL.Checks.ArrivalCommonRadixRequest
