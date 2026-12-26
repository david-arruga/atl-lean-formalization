import ATL.Complexity.ATSClauseTransfer

namespace ATL.Complexity.ATSClauses.NumberTests
open Encoding
private def sat : Instance 3 1 := ⟨fun _ i => (i,true),by decide⟩
private def contra : Instance 1 2 := ⟨fun j _ => (0,j == 0),by decide⟩
private def mixed : Instance 1 1 := ⟨fun _ i => (0,i == 0),by decide⟩

#guard (numbered sat).players.val == 4
#guard (numbered sat).states.val == 9
#guard (numbered contra).states.val == 17
#guard (numbered sat).start.val == 0
#guard mask 3 == #v[false,true,true,true]
#guard (List.finRange (states 2).length).all fun i => encode (decode i) == i
#guard (List.finRange (players 6).length).all fun i => player (name i) == i
#guard (numbered mixed).compile.map modelCheck == some true
#guard (numbered sat).compile.map modelCheck == some true
#guard (numbered contra).compile.map modelCheck == some false
#guard (numbered contra).reports.all Listed.Row.Report.ok
#guard (numbered mixed).reports.all Listed.Row.Report.ok
example : (M mixed).Satisfies (numbered mixed).formula.decode (numbered mixed).start :=
  (numbered_next mixed).mpr ⟨fun _ => true,fun _ => ⟨0,rfl⟩⟩

end ATL.Complexity.ATSClauses.NumberTests
