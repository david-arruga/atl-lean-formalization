import ATL.Encoding.GuardedSparseClock
import ATL.Encoding.GuardedBlind

namespace ATL.Encoding.Guarded.Sparse.Tests
open Listed.Forward Listed.Wire Listed.Wire.Pull.Project.Expand

private def mixed : Menu := ⟨[53,0,10^45,4],by decide,by decide⟩
private def singleton : Menu := ⟨[22],by decide,by decide⟩
private def row : Named 2 1 3 :=
  ⟨#v[true],fun a => if a == 0 then mixed else singleton,
   ⟨[(.conj (.atom 0 4) (.atom 0 4),2),(.neg (.atom 1 4),1),(.top,2)],0⟩⟩
private def runAt (i : Fin 4) : Nat :=
  let j : Joint (dims row) := fun a =>
    if h : a = 0 then ⟨i.val,by subst a; exact i.isLt⟩ else ⟨0,(row.moves a).positive⟩
  ((numbered row).program.run j).val

#guard (lookup 0 []).out == none
#guard (lookup 0 []).cost == 2
#guard (lookup 53 mixed.names).out == some 0
#guard (lookup (10^45) mixed.names).out == some 2
#guard (lookup 4 mixed.names).out == some 3
#guard (lookup 4 mixed.names).cost == 18
#guard (lookup 3 mixed.names).out == none
#guard (lookup 3 mixed.names).cost == 22
#guard (lookup 4 [4,4]).out == some 0
#guard (substitute row 1 4).cost == 11
#guard (substitute row 0 4).cost == 22
#guard (substitute row 0 4).out.eval (fun _ => 3)
#guard !(substitute row 1 4).out.eval (fun _ => 4)
#guard runAt 0 == 1
#guard runAt 1 == 1
#guard runAt 2 == 1
#guard runAt 3 == 2

open Needle
private def before := menu (n:=4) (by decide) Probe.ordinary (standard _)
private def after := menu (n:=4) (by decide) (Probe.changed 3) (altered _)
#guard before.names == [1,2,3,4]
#guard after.names == [1,2,3,0]
#guard printed (exampleGame 5 after) == 15
#guard units (exampleGame 5 before) == 22
#guard (numbered (root 5 before)).program.run (show Joint (dims (root 5 before)) from fun _ => ⟨3,by decide +revert⟩) == 0
#guard (numbered (root 5 after)).program.run (show Joint (dims (root 5 after)) from fun _ => ⟨3,by decide +revert⟩) == 1
example : (model (rows 5 after)).Satisfies test 0 := (at_root _ _).mpr (by decide)
example : ¬ (model (rows 5 before)).Satisfies test 0 := mt (at_root _ _).mp (by decide)

private def small := exampleGame 1 ⟨[0,6],by decide,by decide⟩
private def y := (number small).out
#guard (Bare.attach y.explicit).game.transitionCount == 3
#guard (Bare.readGame y.write.out).isSome
#guard Full.halt (Full.execute (Full.duration y.explicit) (Full.start y.write.out))

private def compactEntries (m : Menu) :=
  let v := (number (exampleGame 5 m)).out
  (Bare.attach (Compression.normalize v).out.explicit).game.transitionCount

#guard compactEntries before == 2
#guard compactEntries after == 3
#guard (number (exampleGame 5 after)).cost > (number (exampleGame 5 ⟨[0],by decide,by decide⟩)).cost
#guard reducedFront (exampleGame 5 after) ≤ ceiling (exampleGame 5 after)

end ATL.Encoding.Guarded.Sparse.Tests
