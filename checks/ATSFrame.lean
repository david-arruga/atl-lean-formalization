import ATL.Complexity.ATSFrameExact
import ATL.Encoding.ListedRaw

namespace ATL.Complexity.ATSFrame.Tests
open Encoding Listed Wire

private def profile (w : Word) :=
  let j := (scan w).1
  ((parse w).cost,j.trace.out.1.isSome,j.trace.out.2,j.trace.bits,j.trace.slots,
    j.work.indexCells,j.work.labelSlots,j.work.staged,j.work.conses,(scan w).2)

private def head (q : Nat) (r : Word) := putHeader 1 (putHeader 1 (putHeader q r))
private def good := frame.bits (prefixOf Raw.x)

#guard profile [] == (2,false,1,0,0,0,0,0,0,0)
#guard profile (List.replicate 8 true) == (129,false,1,8,0,0,0,0,0,23)
-- A truncated start code and a complete but out-of-range one.
#guard profile (head 3 [true]) == (155,false,4,9,0,0,0,0,0,15)
#guard profile (head 3 [true,true]) == (208,false,4,10,0,2,0,0,0,15)
-- Empty menu, then a menu containing an empty proposal.
#guard profile (head 1 [false,true,false]) == (173,false,6,9,0,1,1,0,0,9)
#guard profile (head 1 [false,true,true,false,false]) == (215,true,7,11,2,1,1,3,3,9)
-- A late failure keeps the first row's directory and two pending elements.
#guard profile good.dropLast == (867,false,20,34,2,6,2,12,10,15)
#guard profile good == (930,true,20,35,6,7,2,16,16,15)
#guard profile (encode Raw.x) == (1029,true,20,35,6,7,2,16,16,15)
#guard (parse (encode Raw.x)).out.map Prod.snd == some (putTree Raw.x.formula [])

example (x : Source) (r : Word) :
    (parse (frame.bits (prefixOf x) ++ r)).out = some (prefixOf x,r) :=
  (parse_iff ..).mpr rfl

example (w : Word) :
    (parse w).cost ≤ 40 * (w.length+1)^2 := parse_cost w

end ATL.Complexity.ATSFrame.Tests
