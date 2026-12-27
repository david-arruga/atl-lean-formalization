import ATL.Complexity.ATSPromiseCount

namespace ATL.Complexity.ATSPromise.Count.Tests
open Encoding

private def ok (w : Word) := w == ATSPrintIndex.unary (amount w) ++ false :: rest w
#guard !ok []
#guard !ok [true,true,true]
#guard ok [false]
#guard amount [false,true] == 0
#guard rest [false,true] == [true]
#guard ok [true,false,true,false]
#guard amount [true,true,false,true] == 2
#guard rest [true,true,false,true] == [true]
#guard readHeader [true,true] == none
#guard readHeader [true,false,false] == some (1,[false])

end ATL.Complexity.ATSPromise.Count.Tests
