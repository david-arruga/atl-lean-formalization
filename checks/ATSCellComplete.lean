import ATL.Complexity.ATSCellComplete

namespace ATL.Complexity.ATSCell.Tests
open Encoding Listed ATSPromise Syntax

#guard span [] == 16
#guard slot 5 2 4 3 == 74
#guard remaining 5 74 == 2 && iteration 5 74 == 4 && state 5 74 == 3
#guard remaining 5 76 == 3 && iteration 5 76 == 0 && state 5 76 == 0
#guard !bit [] 0 && !bit [true] 1
#guard region 2 3 0 0 [true,false,true] 1
#guard !region 2 3 0 0 [true,false,true] 0
#guard Guess.positions 3 [true,true,false,false,true,false,false] 2 == 1
#guard Guess.positions 3 [true,true,false,false,true,false,false] 0 == 2
#guard Guess.positions 3 [] 2 == 0

private def x : InputFormula 1 1 := .atom 0
private def c := #v[true]
private def tree : InputFormula 1 1 :=
  .until c (.disj (.next c x) (.always c x)) (.neg x)
#guard sibling 1 1 (putTree tree [false,true]) == [false,true]
#guard sibling 1 1 (putTree tree (putTree tree [])) == putTree tree []
#guard sibling 1 1 (putTree tree []) == []
#guard sibling 1 1 ((putTree tree []).drop 4) == putTree (.neg x) []

example {h : Word} (a : Stable [] h) : bit h 15 ≠ true :=
  rejected a (by rintro ⟨s,d,_⟩; contradiction)
example : InDelta2P ATSOnWords.Holds := listedComplete.1
example (L : Language) (h : InDelta2P L) :
    HardWriter.Reduces L ATSOnWords.Holds := listedComplete.2 L h

end ATL.Complexity.ATSCell.Tests
