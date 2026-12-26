import ATL.Complexity.ATSClauseEmitSize

namespace ATL.Complexity.ATSClauses.Emit.Tests
open Encoding

private def one : Instance 1 1 := ⟨fun _ _ => (0,true),by decide⟩
private def pair : Instance 1 2 := ⟨fun j _ => (0,j == 0),by decide⟩
private def mixed : Instance 3 2 := ⟨fun j i => (i,j == 0),by decide⟩
private def holes : Instance 1000000000 1 :=
  ⟨fun _ i => (if i == 1 then 123 else 999999999,i == 0),by decide⟩
private def root : Point 1 := (encode none,none)
private def loop : Point 1 := ((points 1)[1]'(by rw [points_length]; decide))

#guard (points 2).length == 17
#guard (query 3).out == [false,true,true,false,true,true,true,false,false,false,false]
#guard (start 1).out == [false,false,false,false]
#guard (members one none (0 : Fin 1) root).1.length == 8
#guard (members one (some 0) true root).1.length == 1
#guard (members one (some 0) false root).1.length == 1
#guard (members one none (0 : Fin 1) loop).1 == [loop.1]
#guard (members one (some 0) true loop).1 == [loop.1]
#guard (writeRow one root).cost > (writeRow one loop).cost
#guard (write one).out == Listed.Wire.encode (numbered one)
#guard (write pair).out == Listed.Wire.encode (numbered pair)
#guard (write mixed).out == Listed.Wire.encode (numbered mixed)
#guard (write (compact holes)).out == reductionWord holes
#guard (write (compact pair)).out == reductionWord pair
#guard (Listed.Wire.decode (write one).out).map (fun s => s.players.val) == some 2
#guard (Listed.Wire.decode (write mixed).out).map (fun s => s.states.val) == some 17
#guard (Listed.Wire.decode (write one).out).bind (fun s => s.compile.map modelCheck) == some true
#guard (Listed.Wire.decode (write pair).out).bind (fun s => s.compile.map modelCheck) == some false
#guard (write one).cost == 5921
#guard (write pair).cost == 14924
#guard (write mixed).cost == 30356
#guard (numbered mixed).menuEntries == (8*2+1)*(2+2*3)
#guard (write mixed).cost ≤ 18100*(write mixed).out.length

example : (write (compact pair)).out = reductionWord pair := write_eq _

end ATL.Complexity.ATSClauses.Emit.Tests
