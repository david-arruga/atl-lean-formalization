import ATL.Complexity.ATSSNSATPolynomial

namespace ATL.Complexity.ATSSNSAT.Input.TransferTests
open Encoding

private def copy (sign : Bool) : Instance 1 1 2 where
  clause r _ _ := if r.val = 0 then (.inl 0,true) else (.inr 0,sign)
  earlier := by
    intro r j i t e
    split at e
    · contradiction
    · cases e
      omega
  positive := by decide

private def sample (b : Bool) : Data := ⟨1,1,2,copy b,by decide⟩
private def play (w : Word) : Option Bool := do
  let g ← Listed.Wire.decode (translate w).out
  let a ← g.compile
  return modelCheck a

#guard play (encode (sample false)) == some false
#guard play (encode (sample true)) == some true
#guard play [] == some false
#guard play ((encode (sample true)) ++ [true]) == some false
#guard play ((encode (sample true)).dropLast) == some false
#guard (translate (encode (sample true))).out == reduction (copy true) (by decide)
#guard (translate (encode (sample false))).out == reduction (copy false) (by decide)
#guard let w := encode (sample true)
       (translate w).cost ≤ limit w.length (indexWidth (3*w.length))
#guard let w := encode (sample false)
       (translate w).cost ≤ (36000+fallback.cost)*(w.length+1)^5
#guard (translate []).out == fallback.out
example : ATSOnWords.Holds (translate (encode (sample true))).out :=
  (total _).2.mpr ((yes_encode _).mpr (by unfold ATSSNSAT.Yes; decide))
example : ¬ ATSOnWords.Holds (translate (encode (sample false))).out := by
  rw [(total _).2,yes_encode]
  unfold ATSSNSAT.Yes
  decide

end ATL.Complexity.ATSSNSAT.Input.TransferTests
