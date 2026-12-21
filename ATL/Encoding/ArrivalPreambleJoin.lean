import ATL.Encoding.ArrivalPreambleBound

/-! Exact split for a final sequence of reverse transfers onto the unconsumed query. -/
namespace ATL.Encoding.Listed.Forward.Preamble
open Slices

def assembled (x : GameInput) :=
  output x ++ (Feed.target x).aux.refs.reverse ++
    (Feed.target x).data.result.reverse ++ (Feed.target x).aux.input

theorem join (x : GameInput) :
    assembled x = (Tape.assemble (view x)).1.1 := by
  rw [← Feed.collected]
  simp only [assembled,output,bits,Pilot.pair,ids,Feed.collect,view,
    Field.positive,Field.dest,Block.positive,Block.index,List.append_assoc]
  rfl

end ATL.Encoding.Listed.Forward.Preamble
