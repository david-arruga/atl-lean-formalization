import ATL.Encoding.ArrivalBarePrime

/-! The original finite control reaches the directory from just a model
and a suffix. No external count or starting address is supplied. -/
namespace ATL.Encoding.Listed.Forward.Bare
open Engine Wire.Pull.Header

def launch (x : GameInput) (v : Word) :=
  Pilot.st .done (rows x ++ v) (MenuControl.push (putIndex x.start []) [])
    (MenuControl.push (Pilot.pair x.players.val x.atoms.val) [])
    x.players.val x.atoms.val x.states.val (indexWidth x.states.val) 0 (indexWidth x.states.val)

theorem pilot (x : GameInput) (v : Word) :
    let a := Pilot.boot (source x ++ v)
    Local.run Pilot.prog (Pilot.time x) a = launch x v ∧
    ∀ n, Pilot.prog.final (Local.run Pilot.prog n a).pc = true ↔ Pilot.time x ≤ n := by
  have g := Pilot.before (rows x ++ v) x.players.val x.atoms.val x.states.val
    (putIndex x.start []) x.states.property (by simp [putIndex_length])
  simp only [source,← putHeader_append,List.append_assoc]
  exact Local.halt _ g rfl rfl rfl

def beginRows (x : GameInput) (v : Word) :=
  let u := Prime.total x
  Feed.boundary u (rows x ++ v) (MenuControl.push (Preamble.output x) []) (Tags.field u (build x.states.val))
    [] x.states.val x.atoms.val x.players.val (indexWidth x.states.val)

theorem setup (x : GameInput) (v : Word) :
    run (Engine.setup x) (boot (source x ++ v)) = directory (beginRows x v) := by
  let f := emit (rows x ++ v) (Tags.field (Prime.total x) (build x.states.val))
    x.states.val x.players.val x.atoms.val (indexWidth x.states.val)
  rw [Engine.setup,add,add (Pilot.time x),boot,segment Pilot.prog _ header_step (pilot x v)]
  change run _ (liftCount x (Prime.count (countIn x v))) = _
  rw [add,add (remaining x),liftCount,segment Prime.prog _ (count_step _ _ _ _) (runPrime x v)]
  change run _ (f (Preamble.start x)) = _
  unfold f
  rw [add,segment Preamble.prog _ (emit_step _ _ _ _ _ _) (Preamble.execution x)]
  rfl

end ATL.Encoding.Listed.Forward.Bare
