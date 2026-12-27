import ATL.Complexity.ImplicitChallengeComplete

namespace ATL.Complexity.Implicit.Hard
open Encoding ATSClauses

example : InSigma2P Wire.Pre ∧ ∀ L, InSigma2P L → HardWriter.Reduces L Wire.Pre :=
  Upper.complete

example : InDelta3P Wire.Holds ∧ ∀ L, InDelta3P L → HardWriter.Reduces L Wire.Holds :=
  complete

example : InDelta3P Cells.Wide.Holds ∧ ∀ L, InDelta3P L → HardWriter.Reduces L Cells.Wide.Holds :=
  wideComplete

example {L : Language} (h : InDelta3P L) :
    ∃ f, HardWriter.Timed f ∧ ∀ w, (Wire.Holds (f w) ↔ L w) ∧ (Cells.Wide.Holds (f w) ↔ L w) :=
  common h

#guard putTree (query 4 4 2) [] == chunk 4 4 ++ chunk 4 4 ++ atomBits 0
#guard (mask 4 4).toList == [true,true,true,true,false]
#guard menuWord 2 2 == [true,true,false,true,true,false,true,true,true,false]
#guard (Wire.decode (output (by decide : 2+2 ≤ 4) 4 [[]] (by decide))).isSome
#guard (Wire.decode (output (by decide : 1+1 ≤ 2) 2 [] (by decide))).isSome

end ATL.Complexity.Implicit.Hard
