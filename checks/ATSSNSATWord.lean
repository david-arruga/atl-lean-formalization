import ATL.Complexity.ATSSNSATWire
import ATL.Complexity.ATSClausePrint

/-! A true first level and a dependent second level. Both use a
single clause. Repeating the negated answer must make the second
answer false. Repeating the positive answer must make it true. -/
namespace ATL.Complexity.ATSSNSAT.WordTests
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

private def check (sgn : Bool) (r : Fin 2) : Option Bool := do
  let g ← Listed.Wire.decode (word (copy sgn) r 2)
  let a ← g.compile
  return modelCheck a

#guard (team 1 2).toList == [false,true,true,true]
#guard (full 1 2).toList == [true,true,true,true]
#guard (tag 1 2).toList == (team 1 2).toList
#guard (question 1 2 2).out.length == 122
#guard (rootPos 1 (0 : Fin 2)).val == 2
#guard (rootPos 1 (1 : Fin 2)).val == 13
#guard (Listed.Wire.decode (reduction (copy true) (by decide))).map
    (fun s => s.start.val) == some 13
#guard check false 0 == some true
#guard check false 1 == some false
#guard check true 1 == some true

example : ¬ ATSOnWords.Holds (reduction (copy false) (by decide)) :=
  fun h => (by unfold Yes; decide : ¬ Yes (copy false) (by decide)) ((last_word _ _).mp h)
example : ATSOnWords.Holds (reduction (copy true) (by decide)) :=
  (last_word _ _).mpr (by unfold Yes; decide)

end ATL.Complexity.ATSSNSAT.WordTests

namespace ATL.Complexity.ATSClauses.Binary.PrintTests
private def test : Instance 1000000000 1 :=
  ⟨fun _ i => (if i.val = 2 then 999999999 else 0,i == 0),by decide⟩
#guard (write test).out.length == 188
#guard (write test).cost == 1483
#guard (parse (write test).out).out.map names == some ((ids test).map code)
#guard (translate (write test).out).out == reductionWord test
end ATL.Complexity.ATSClauses.Binary.PrintTests
