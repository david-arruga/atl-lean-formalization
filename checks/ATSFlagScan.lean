import ATL.Complexity.ATSFlagScanLength
import ATL.Complexity.ATSFlagScanPrefix

namespace ATL.Complexity.ATSFlagScan.Tests
open Encoding ATSPrintIndex

#guard bits [] == [false]
#guard bits [⟨[],[]⟩] == [true,false,false,false]
#guard bits [⟨[],[[]]⟩] == [true,false,true,false,false,false]
#guard bits [⟨[],[[[]]]⟩] == [true,false,true,true,false,false,false,false]
#guard bits [⟨[false],[[[false,true]]]⟩] ==
  [true,true,false,false,true,true,true,false,true,true,false,false,false,false]
#guard render [] == [false]
#guard render [⟨[false],[[[false,true]]]⟩] ==
  [false,true,true,false,true,false,true] ++ unary 16 ++
    (false :: unary 7) ++ (false :: unary 3) ++ [false,true,false]

private def c : ATSClauses.Instance 1 1 where
  clause _ i := (0, i == 0)
  positive := by decide

private def sink : ATSClauses.State 1 := some (0,fun i => i == 1)

#guard One.same sink sink
#guard !(One.same sink none)
#guard !(One.same sink (some (0,fun i => i == 2)))
#guard !(One.same (some (0,fun _ => false) : ATSClauses.State 2) (some (1,fun _ => false)))
#guard One.moves c none none == [false :: unary 8]
#guard (One.moves c sink none).map (fun v => v.count true) == [1]
#guard (One.moves c sink (some 0)).map (fun v => v.count true) == [1,1]
#guard (bits (clause c)).length == 622
#guard render (clause c) == tableInput (ATSClauses.row c)

private def s : ATSSNSAT.Instance 1 1 2 where
  clause r _ i := (if r.val = 0 then .inl 0 else .inr 0, i == 2)
  earlier r j i t e := by
    split at e
    · contradiction
    · simp only [Sum.inr.injEq] at e
      subst t
      omega
  positive := by decide

#guard (Seq.moves s (.negative 0) none).map (fun v => v.take 3) ==
  List.replicate 3 [false,true,false]
#guard (Seq.moves s (.middle 1) none).map (fun v => (v.drop 11).take 3) ==
  List.replicate 3 [false,false,true]
#guard (bits (sequential s)).length == 9439
#guard render (sequential s) == tableInput (ATSSNSAT.directory s).row

example {m n : Nat} (x : ATSClauses.Instance m n) :
    render (clause x) = tableInput (ATSClauses.row x) := clause_eq x

example {m n p : Nat} (x : ATSSNSAT.Instance m n p) :
    render (sequential x) = tableInput (ATSSNSAT.directory x).row := sequential_eq x

example {xs ys : List Row} {u v : Word} (e : bits xs ++ u = bits ys ++ v) :
    xs = ys ∧ u = v := bits_prefix _ _ _ _ e

end ATL.Complexity.ATSFlagScan.Tests
