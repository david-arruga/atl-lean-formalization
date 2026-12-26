import ATL.Satisfiability.TreeSetup

namespace ATL.AlternatingTree.Generate.Tests

#guard (selections ([] : List Nat)).out == [[]]
#guard (selections ([] : List Nat)).probes == 2
#guard (selections [1,2,1]).out == [[],[1],[2],[2,1],[1],[1,1],[1,2],[1,2,1]]
#guard (selections [1,2,1]).probes == 46
#guard (product ([] : List Bool) [3,4]).probes == 7
#guard (product [true,false] ([] : List Nat)).probes == 1
#guard (product [true,false] [1,1]).out == [(1,true),(1,false),(1,true),(1,false)]
#guard (cells [true,true]).probes == 73
#guard (indices 0).out.isEmpty
#guard (indices 3).out == [0,1,2]
#guard (actions [true,true] [()] (List.finRange 1)).out.length == 16
#guard (actions [true,true] ([] : List Unit) (List.finRange 1)).out.isEmpty
#guard (actions [true,true] ([] : List Unit) (List.finRange 1)).probes > 80
#guard (actions [true,true] [()] (List.finRange 0)).out == [((),[])]
#guard (domain [true,true] (fun _ => true)).out.2.map Cell.onSet ==
  [[],[true],[true],[true,true]]
#guard (domain [true,true] (fun _ => true)).out.1 == 9
#guard (domain [true,true] (fun _ => false)).out.2.length == 9
#guard (domain ([] : List Bool) id).out.2.length == 1

end ATL.AlternatingTree.Generate.Tests
