import ATL.Encoding.ArrivalEngineHalt

/-! Charge the final transfers to the size of the shared word and the
setup to the restoring scan, two widths, address and prefix. -/
namespace ATL.Encoding.Listed.Forward.Engine
theorem size (x : GameInput) : (word (finalDeck x)).length ≤ 9*(encodeGame x).length^3 := by
  apply (Feed.success _ _ _).1
  rw [Feed.write,Slices.parse_eq,decodeGame_encode,output]
  exact Feed.ok x

theorem setup_le (x : GameInput) :
    let N := (encodeGame x).length
    setup x ≤ 21*N^2+43*N+34 := by
  have a := Prime.aggregate x
  rw [split,Prime.budget] at a
  have b := Preamble.bound x
  have c := Pilot.bound x
  unfold setup
  dsimp only at *
  omega

def budget (N : Nat) := 141*N^3+71*N^2+75*N+38

theorem aggregate (x : GameInput) : time x ≤ budget (encodeGame x).length := by
  have a := setup_le x
  have b := Feed.aggregate x
  have c := size x
  have d := length (finalDeck x)
  unfold Feed.budget at b
  unfold time through budget
  dsimp only at *
  omega

end ATL.Encoding.Listed.Forward.Engine
