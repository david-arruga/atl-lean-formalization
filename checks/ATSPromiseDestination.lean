import ATL.Complexity.ATSPromiseDestination

namespace ATL.Complexity.ATSPromise.Destination.Tests
open Encoding

#guard result 1 [] == none
#guard result 1 [true] == none
#guard result 1 [false,true] == some (0,[true])
#guard result 3 [false] == none
#guard result 3 [true,true,false] == none
#guard result 3 (putIndex (2 : Fin 3) [false,true]) == some (2,[false,true])
#guard decodedValue 3 [true,true] == 0
#guard decodedValue 5 (putIndex (4 : Fin 5) [true,false,true]) == 4
#guard (List.finRange 3).flatMap (piece [true,true,false]) == []
#guard (List.finRange 3).flatMap (piece (putIndex (2 : Fin 3) [true])) == [true,true]
#guard !(matchesAt [] (0 : Fin 1))
#guard matchesAt [false,false,true] (0 : Fin 3)

end ATL.Complexity.ATSPromise.Destination.Tests
