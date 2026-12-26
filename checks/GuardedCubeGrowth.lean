import ATL.Encoding.GuardedCubeGrowth

namespace ATL.Encoding.Guarded.Cube.Tests

private def total (k e : Nat) :=
  2^k+1 + sum (fun i => entries ((padded k e i).menus))

#guard total 1 0 == 7
#guard total 1 5 == 12
#guard total 2 0 == 13
#guard total 2 11 == 24
#guard total 3 0 == 25
#guard total 3 23 == 48
#guard total 4 0 == 49
#guard entries ((padded 2 11 0).menus) == 4
#guard entries ((padded 2 11 1).menus) == 12
#guard entries ((padded 2 11 2).menus) == 1
#guard (padded 2 11 1).next (fun a => ⟨0,((padded 2 11 1).menus a).property⟩) == 1
#guard (padded 2 11 1).next
  (joinMove (d := (padded 2 11 1).menus) ⟨11,by decide⟩
    (fun a => ⟨0,((padded 2 11 1).menus a.succ).property⟩)) == 1

end ATL.Encoding.Guarded.Cube.Tests
