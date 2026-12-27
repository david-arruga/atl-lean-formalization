import ATL.Complexity.ATSCellWindow

/-! Specialize the physical predicate to the exact six constructors.
Each child reference retains the unparsed suffix after that child. -/
namespace ATL.Complexity.ATSCell
open Encoding Listed ATSPromise
variable (s : Source) (h z : Word) (i : Fin s.states.val) (j : Nat)
  (c : ATSOracle.Team s) (f g : ATSOracle.Tree s) (r : Word)

theorem indexValue {n : Nat} (a : Fin n) (r : Word) :
    Destination.decodedValue n (putIndex a r) = a.val := by
  have t : Destination.result n (putIndex a r) = some (a,r) := by
    apply ((Field.dest n).exactRead ..).mpr
    change putIndex a r = putIndex a [] ++ r
    rw [← putIndex_append,List.nil_append]
  rw [Destination.decodedValue,t]

theorem atom (a : Fin s.atoms.val) :
    gateAt s h (putTree (.atom a : ATSOracle.Tree s) r) z i j ↔
      (s.rows i).labels[a.val] = true := by
  simp [gateAt,Syntax.tagAt,putTree,indexValue,bit]

theorem neg :
    gateAt s h (putTree (.neg f) r) z i j ↔ ¬ child s h (putTree f r) i := by
  simp [gateAt,Syntax.tagAt,putTree]

theorem disj :
    gateAt s h (putTree (.disj f g) r) z i j ↔
    child s h (putTree f (putTree g r)) i ∨ child s h (putTree g r) i := by
  simp [gateAt,Syntax.tagAt,putTree,Syntax.sibling_eq]

theorem next :
    gateAt s h (putTree (.next c f) r) z i j ↔
    query s h (c.toList ++ putTree f r) z i (putTree f r).length (width s) := by
  simp [gateAt,Syntax.tagAt,putTree]

theorem always :
    gateAt s h (putTree (.always c f) r) z i j ↔
    j = 0 ∨ (child s h (putTree f r) i ∧
      query s h (c.toList ++ putTree f r) z i (putTree (.always c f) r).length (j-1)) := by
  simp [gateAt,Syntax.tagAt,putTree]

theorem untilEq :
    gateAt s h (putTree (.until c f g) r) z i j ↔
    child s h (putTree g r) i ∨ (¬ j = 0 ∧ child s h (putTree f (putTree g r)) i ∧
      query s h (c.toList ++ putTree f (putTree g r)) z i
        (putTree (.until c f g) r).length (j-1)) := by
  simp [gateAt,Syntax.tagAt,putTree,Syntax.sibling_eq]

end ATL.Complexity.ATSCell
