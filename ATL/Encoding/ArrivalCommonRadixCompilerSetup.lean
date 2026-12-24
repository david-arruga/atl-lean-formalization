import ATL.Encoding.ArrivalCommonRadixCompilerCalls

namespace ATL.Encoding.Listed.Forward.Common.Restricted.Compiler
open Stack MenuControl
variable (x : GameInput) (u : Word)

def boot (w : Word) := parse (Pilot.boot w)
def point := push (putIndex x.start []) []
def pair := push (Pilot.pair x.players.val x.atoms.val) []
def directory := Bare.rows x ++ u
def saved := push (Front.targets x) []
def frame := Prime.upper (Capture.result x u).data

def entry := Join.first (Extract.init .seed (directory x u) x.players.val x.atoms.val
  x.states.val (indexWidth x.states.val) (indexWidth (Prime.total x)) 0 0)
def staged := dictionary (push (Preamble.output x) []) (saved x) (entry x u)

def setup := (Pilot.time x+1) + ((Census.time x+1) +
  ((Gauge.widthTime (Prime.total x)+1) + (Preamble.time x+1)))

theorem parsed :
    run (Pilot.time x+1) (boot (Bare.source x ++ u)) =
      collect (point x) (pair x) x.states.val (indexWidth x.states.val) (Capture.start x u) := by
  rw [add (Pilot.time x),boot,segment _ _ parseStep (Bare.pilot x u)]
  rfl

theorem captured :
    run (Census.time x+1)
      (collect (point x) (pair x) x.states.val (indexWidth x.states.val) (Capture.start x u)) =
    width (point x) (pair x) x.states.val (indexWidth x.states.val)
      (Gauge.loadWidth (frame x u) (Prime.total x)) := by
  rw [add (Census.time x),segment _ _ (collectStep _ _ _ _) (Capture.complete x u)]
  rfl

theorem measured :
    run (Gauge.widthTime (Prime.total x)+1)
      (width (point x) (pair x) x.states.val (indexWidth x.states.val)
        (Gauge.loadWidth (frame x u) (Prime.total x))) =
    identity (directory x u) (saved x) x.states.val x.players.val x.atoms.val
      (indexWidth x.states.val) (Preamble.start x) := by
  have pos : 0 < Prime.total x := (Slices.capacity (Slices.view x)).property
  rw [add (Gauge.widthTime _),segment _ _ (widthStep _ _ _ _)
    (Gauge.width .source _ _ pos (by decide))]
  rfl

theorem prepared :
    run (setup x) (boot (Bare.source x ++ u)) = staged x u := by
  rw [setup,add,parsed,add,captured,add,measured,add (Preamble.time x),
    segment _ _ (identityStep _ _ _ _ _ _) (Preamble.execution x)]
  rfl

end ATL.Encoding.Listed.Forward.Common.Restricted.Compiler
