import ATL.Encoding.ArrivalCommonFirstSlot
namespace ATL.Checks.ArrivalCommonSavings
open Encoding Encoding.Listed Encoding.Listed.Forward Common Savings
open Wire.Pull.Project.Expand

def trial (g : Bare.Game) : Bool :=
  let d := Bare.table g
  let c := compact g
  let D := (Bare.encode d).length
  let L := (Common.encode c).length
  let B := 1+indexWidth c.states.val
  let n := LinearOutput.Marker.time g
  let k := g.players.val
  let q := g.states.val
  D + q + memberships c * B == L + 2*localRefs c + (Bare.attach g).game.sharedCount * B &&
    D ≤ (k+2)*L && Writer.ledger d == Writer.ticks d &&
    n == Gate.time (Bare.attach g) + tailTicks g && 3*D + 2*L + 2 ≤ n &&
    2*D ≤ tailTicks g && tailTicks g ≤ 76*(k+2)*L

def sample (g : Bare.Game) :=
  let d := Bare.table g
  ((Bare.encode d).length,(Common.encode (compact g)).length,Writer.ledger d,
    LinearOutput.Marker.time g)

#guard sample (Pipeline.single 1) == (27,28,420,1290)
#guard sample (Full.exampleGame 1) == (37,36,578,1825)
#guard sample (Full.exampleGame 3) == (106,69,1284,5889)
#guard sample (Full.exampleGame 7) == (395,142,3502,27217)

set_option maxHeartbeats 0 in
#guard (List.range 10).all fun i => trial (Pipeline.single i) && trial (Full.exampleGame i)
set_option maxHeartbeats 0 in
#guard (List.range 5).all fun i => trial (Common.family i)

example (g : Bare.Game) (s : Word) : Plain g (Bare.encode (Bare.table g) ++ s) := by
  obtain ⟨d,r,e,h⟩ := original_plain g
  exact ⟨d,r ++ s,(Bare.read_iff ..).mpr (by rw [(Bare.read_iff ..).mp e,List.append_assoc]),h⟩

#print axioms ATL.Encoding.Listed.Forward.Common.Savings.materialization
#print axioms ATL.Encoding.Listed.Forward.Common.Savings.clock
#print axioms ATL.Encoding.Listed.Forward.Common.Scanner.projected
#print axioms ATL.Encoding.Listed.Forward.Common.Scanner.first_slot
#print axioms ATL.Encoding.Listed.Forward.Common.Writer.ledger_halt
end ATL.Checks.ArrivalCommonSavings
