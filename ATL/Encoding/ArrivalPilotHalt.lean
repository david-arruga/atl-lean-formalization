import ATL.Encoding.ArrivalPilotPoint

/-! Precise header endpoint for a validated input. The number of
unary marks and the saved point field come from the original bits. -/
namespace ATL.Encoding.Listed.Forward.Pilot
open MenuControl Block

def time (x : GameInput) := price x.players.val x.atoms.val x.states.val

def ready (x : GameInput) :=
  st .done (Census.suffix x) (push (putIndex x.start []) [])
    (push (pair x.players.val x.atoms.val) [])
    x.players.val x.atoms.val x.states.val (indexWidth x.states.val) 0 (indexWidth x.states.val)

theorem raw (x : GameInput) :
    encodeGame x = putHeader x.players.val (putHeader x.atoms.val
      (putHeader x.states.val (putIndex x.start [] ++ Census.suffix x))) := by
  rw [Census.suffix,Feed.suffix]
  simp only [encodeGame,positive,index,seq_bits,← putHeader_append,List.nil_append,
    Slices.parts,List.flatMap_map]
  rfl

theorem execution (x : GameInput) :
    Local.run prog (time x) (boot (encodeGame x)) = ready x ∧
    ∀ n, prog.final (Local.run prog n (boot (encodeGame x))).pc = true ↔ time x ≤ n := by
  have g := before (Census.suffix x) x.players.val x.atoms.val x.states.val
    (putIndex x.start []) x.states.property (by simp [putIndex_length])
  rw [raw x]
  exact Local.halt _ g rfl rfl rfl

theorem bound (x : GameInput) :
    time x ≤ Gauge.widthTime x.states.val + 2*(encodeGame x).length + 3 := by
  rw [time,price,encodeGame_length]
  omega

end ATL.Encoding.Listed.Forward.Pilot
