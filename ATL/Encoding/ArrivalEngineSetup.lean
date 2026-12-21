import ATL.Encoding.ArrivalEngineSegment

/-! All transitions between subroutines are idle except for the program
counter. In particular the row count and widths are never reloaded. -/
namespace ATL.Encoding.Listed.Forward.Engine
open MenuControl Wire.Pull.Header

def boot (w : Word) := header (Pilot.boot w)

def liftCount (x : GameInput) :=
  count (push (putIndex x.start []) []) (push (Pilot.pair x.players.val x.atoms.val) [])
    x.states.val (indexWidth x.states.val)

def liftEmit (x : GameInput) :=
  emit (Census.suffix x) (Tags.field (Prime.total x) (build x.states.val))
    x.states.val x.players.val x.atoms.val (indexWidth x.states.val)

def enter (x : GameInput) (z : Feed.State) : Feed.State :=
  { z with aux := { z.aux with refs := z.aux.refs ++ push (Preamble.output x) [] } }

theorem load (x : GameInput) :
    run (Pilot.time x+1) (boot (encodeGame x)) = liftCount x (Prime.count (Census.start x)) := by
  rw [add,boot,segment Pilot.prog _ header_step (Pilot.execution x)]
  rfl

theorem prepare (x : GameInput) :
    run (remaining x+1) (liftCount x (Prime.count (Census.start x))) =
      liftEmit x (Preamble.start x) := by
  rw [add,liftCount,segment Prime.prog _ (count_step _ _ _ _) (resume x)]
  rfl

theorem writePrefix (x : GameInput) :
    run (Preamble.time x+1) (liftEmit x (Preamble.start x)) =
      directory (enter x (Feed.start x)) := by
  rw [add,liftEmit,segment Preamble.prog _ (emit_step _ _ _ _ _ _) (Preamble.execution x)]
  rfl

def setup (x : GameInput) := Pilot.time x+1 + (remaining x+1 + (Preamble.time x+1))

theorem start (x : GameInput) :
    run (setup x) (boot (encodeGame x)) = directory (enter x (Feed.start x)) := by
  rw [setup,add,load,add,prepare,writePrefix]

end ATL.Encoding.Listed.Forward.Engine
