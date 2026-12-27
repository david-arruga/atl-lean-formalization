import ATL.Complexity.ATSPrintIndexVisits
import ATL.Complexity.ATSPrintIndexLength

namespace ATL.Complexity.ATSPrintIndex.Final.Tests
open Encoding ATSStack

private def sample : Listed.Row 1 1 2 where
  labels := #v[true]
  moves _ := [[1,0,1],[]]
  positive _ := by decide

private def other : Listed.Row 1 1 2 where
  labels := #v[false]
  moves _ := [[]]
  positive _ := by decide

private def f (i : Fin 2) := if i.val = 0 then sample else other

private def explicit : Word := [false] ++
  [true,true,true,true,false,true] ++ (unary 16 ++ (false :: unary 7)) ++
  (false :: unary 7) ++ (unary 16 ++ (false :: unary 7)) ++
  (false :: unary 3) ++ (false :: unary 3) ++ [false,true,false] ++
  [true,true,false,true,false,true] ++ (false :: unary 3) ++ [false,true,false]

#guard tableInput f == explicit
#guard Flat.table f == explicit
#guard Flat.push (Flat.push (Flat.table f) []) [] == explicit
#guard Flat.tableSize f == explicit.length
#guard compact 1 f 3 .table == explicit
#guard compact 1 f 3 .count == []
#guard compact 1 f 3 .size == unary 2
#guard compact 1 f 3 .depth == unary 3
#guard compact 1 f 3 .players == unary 1
#guard compact 1 f 3 .atoms == unary 1
#guard compact 1 f 3 .start == unary 1
#guard (Listing.data (A := Tracks)).length == 42
#guard (Listing.data (A := Tracks)).countP (fun i => (pins i).isSome) == 9
#guard (Listing.data (A := Tracks)).all fun i =>
  Program.route pins [] (compact 1 f 3) i == Join.set dst (prepare 1 f 3) [] i

#guard Flat.visit id [false,true,false,true] 2 == Flat.emit 3 ++ Flat.emit 5
#guard Flat.visit id [false,false] 3 == []
#guard Flat.visit id [true,true] 0 == (false :: unary 7) ++ unary 16 ++ (false :: unary 7)

example {k p N : Nat} (root : Fin N) (rows : Fin N → Listed.Row k p N) (steps : Nat) :
    Program.route pins [] (compact root rows steps) = Join.set dst (prepare root rows steps) [] :=
  expand root rows steps

example {m n : Nat} (x : ATSClauses.Instance m n) :
    tableInput (ATSClauses.row x) = Flat.ClauseScan.produce x :=
  Flat.ClauseScan.exact_stream x

example {m n p : Nat} (x : ATSSNSAT.Instance m n p) :
    tableInput (ATSSNSAT.directory x).row = Flat.SequentialScan.produce x :=
  Flat.SequentialScan.exact_stream x

end ATL.Complexity.ATSPrintIndex.Final.Tests
