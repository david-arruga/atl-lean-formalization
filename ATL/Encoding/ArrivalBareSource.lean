import ATL.Encoding.ArrivalMeasureSeparation

/-! Split source and target just above the query. The same restoring count
works over any suffix, including an empty one. -/
namespace ATL.Encoding.Listed.Forward.Bare
open Slices MenuControl

def rows (x : GameInput) := (parts x).flatMap Feed.raw

def source (x : GameInput) :=
  putHeader x.players.val (putHeader x.atoms.val
    (putHeader x.states.val (putIndex x.start [] ++ rows x)))

def result (x : GameInput) :=
  Preamble.output x ++ (Feed.target x).aux.refs.reverse ++ (Feed.target x).data.result.reverse

theorem input (x : GameInput) : source x ++ putTree x.formula [] = encodeGame x := by
  rw [Pilot.raw,Census.suffix,Feed.suffix]
  simp only [source,rows,List.append_assoc,← putHeader_append]

theorem output (x : GameInput) :
    result x ++ putTree x.formula [] = Shared.encode (Shared.pack x) := by
  rw [← Measure.packed,Engine.output,← Preamble.join]
  rfl

def countIn (x : GameInput) (v : Word) :=
  Census.boot (rows x ++ v) x.atoms.val x.players.val x.states.val (indexWidth x.states.val)

def countOut (x : GameInput) (v : Word) :=
  Census.done (rows x ++ v) x.atoms.val x.players.val x.states.val (indexWidth x.states.val)
    (Prime.total x)

theorem census (x : GameInput) (v : Word) :
    Local.run Census.prog (Census.time x) (countIn x v) = countOut x v ∧
    ∀ n, Census.prog.final (Local.run Census.prog n (countIn x v)).pc = true ↔
      Census.time x ≤ n := by
  have g := Census.before (parts x) v _ (Feed.fits x)
  dsimp only at g
  rw [show (parts x).length = x.states.val by simp [parts]] at g
  exact Local.halt Census.prog g rfl rfl rfl

end ATL.Encoding.Listed.Forward.Bare
