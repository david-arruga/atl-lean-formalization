import ATL.Encoding.GuardedProbe

namespace ATL.Encoding.Guarded.Probe.Tests

#guard run (scan (List.finRange 0)) ordinary == (false,[])
#guard run (scan (List.finRange 4)) ordinary == (false,[0,1,2,3])
#guard run (scan (List.finRange 4)) (changed 0) == (true,[0])
#guard run (scan (List.finRange 4)) (changed 2) == (true,[0,1,2])
#guard run (scan (List.finRange 4)) (changed 3) == (true,[0,1,2,3])

private def adaptive : Tree 4 Nat :=
  .read 1 fun v => .read (if v = 0 then 3 else 1) Tree.leaf

#guard run adaptive ordinary == (2,[1,1])
#guard run adaptive (changed 0) == (2,[1,1])
#guard run adaptive (changed 1) == (4,[1,3])
#guard run adaptive (changed 3) == (2,[1,1])

end ATL.Encoding.Guarded.Probe.Tests
