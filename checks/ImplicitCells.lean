import ATL.Complexity.ImplicitWideMembership

namespace ATL.Complexity.Implicit.Cells.Tests
open Encoding Guarded

private def row (i : Fin 2) : Guarded.Row 1 1 2 :=
  ⟨#v[i == 0],fun _ => ⟨1,by decide⟩,⟨[(.atom 0 42,0)],1⟩⟩
private def game : Guarded.Input :=
  ⟨⟨1,by decide⟩,⟨1,by decide⟩,⟨2,by decide⟩,0,row⟩
private def p : InputFormula 1 1 := .atom 0
private def f : InputFormula 1 1 := .until #v[true] (.disj (.neg p) p) p
private def src : Source := ⟨game,f⟩
private def w := wire src
#guard (Wire.decode w).isSome
#guard !(Wire.decode (w ++ [false])).isSome
#guard !(Wire.decode w.dropLast).isSome
#guard ATSWide.marked (.disj p p)
#guard !(ATSWide.marked (.neg (.neg p)))
#guard ATSCell.slot (rad src) (size src) (width src) 0 < ATSCell.span w - 1
#guard Stream.pastRows 1 1 2 2 (ATSPromise.Checked.data w) == putTree f []
#guard (Stream.pastRows 1 1 2 1 (ATSPromise.Checked.data w)).head? == some false
#guard (row 0).program.run (d:=(row 0).menus) (fun _ => ⟨0,Nat.zero_lt_succ 0⟩) == 1

example : Wide.trigger src (putTree f []) :=
  (Wide.trigger_iff (s:=src) #v[true] (.disj (.neg p) p) p []).mpr rfl
example : InDelta3P Wire.Holds := membership
example : InDelta3P Wide.Holds := Wide.membership

end ATL.Complexity.Implicit.Cells.Tests
