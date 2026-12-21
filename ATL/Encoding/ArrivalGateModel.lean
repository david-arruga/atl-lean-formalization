import ATL.Encoding.ArrivalGateWord

/-! Start at the first cell of an ordinary read-only binary input, with
all thirty work tapes blank. On the promise of a model no guard runs. -/
namespace ATL.Encoding.Listed.Forward.Gate
open Complexity

def reader : Machine 1 0 :=
  ⟨0,fun _ => none,fun q s => ⟨q,s,.stay⟩⟩

def source (w : Word) : System 1 0 := seek 0 w 0

def time (x : GameInput) := (3*(Bare.source x).length+2)+2*Engine.time x

theorem length (x : GameInput) :
    (Bare.source x).length ≤ 4*(Measure.units x)^2+2*Measure.units x+3 := by
  have g := congrArg List.length (Bare.input x)
  rw [List.length_append,encodeGame_length,putTree_length,List.length_nil] at g
  have m := Measure.bound x
  have a := (Measure.widths x).1
  unfold Measure.mass at m
  have : x.players.val+x.atoms.val+x.states.val ≤ Measure.units x := by unfold Measure.units; omega
  omega

theorem cubic (x : GameInput) : time x ≤ 831*(Measure.units x)^3 := by
  have a := length x
  have b := Measure.cubic x
  obtain ⟨_,_,_,_,c,d⟩ := Measure.scale x
  have h : 0 < Measure.units x := by unfold Measure.units; have := x.states.property; omega
  unfold time
  omega

theorem loadedModel (x : GameInput) (j : Nat) :
    let w := Bare.source x
    run reader (3*w.length+2+j) (source w) = active 0 w (Engine.after j (loaded w)) := by
  intro w
  rw [source,add,handoff,engine]

end ATL.Encoding.Listed.Forward.Gate
