import ATL.Complexity.ATSSNSATReduction

namespace ATL.Complexity.ATSSNSAT.WritingTests
private def exampleGame (sign : Bool) : Instance 1 1 2 where
  clause r _ _ := if r.val = 0 then (.inl 0,true) else (.inr 0,sign)
  earlier := by
    intro r j i t e
    split at e
    · contradiction
    · cases e
      omega
  positive := by decide

#guard (write (exampleGame false) (by decide)).out == reduction (exampleGame false) (by decide)
#guard (write (exampleGame true) (by decide)).out == reduction (exampleGame true) (by decide)
#guard (write (exampleGame true) (by decide)).cost ≤ bound 1 1 2
#guard (write (exampleGame false) (by decide)).out != (write (exampleGame true) (by decide)).out

example : ¬ ATSOnWords.Holds (write (exampleGame false) (by decide)).out :=
  fun h => (by unfold Yes; decide : ¬ Yes (exampleGame false) (by decide))
    ((compiled _ _).2.1.mp h)
example : ATSOnWords.Holds (write (exampleGame true) (by decide)).out :=
  (compiled _ _).2.1.mpr (by unfold Yes; decide)

end ATL.Complexity.ATSSNSAT.WritingTests
