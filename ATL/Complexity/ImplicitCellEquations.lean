import ATL.Complexity.ImplicitCellWindow

/-! Local gate equations. Boolean history facts are independent of both input blocks. -/
namespace ATL.Complexity.Implicit.Cells
open Encoding ATSPromise ATSRetained.Family

open ATSCell (base slot span state layer remaining iteration bit team region bitRead code
  space unpack earlierChild earlierRound spare cut separate indexValue)
variable (s : Source) (h z y : Word) (i : Fin s.states.val) (j : Nat)
  (c : Mask s) (f g : Tree s) (r : Word)

theorem atom (a : Fin s.atoms.val) :
    gateAt s h (putTree (.atom a : Tree s) r) z y i j ↔
      (s.rows i).labels[a.val] = true := by
  simp [gateAt,Syntax.tagAt,putTree,indexValue,bit]

theorem neg :
    gateAt s h (putTree (.neg f) r) z y i j ↔ ¬ child s h (putTree f r) i := by
  simp [gateAt,Syntax.tagAt,putTree]

theorem disj :
    gateAt s h (putTree (.disj f g) r) z y i j ↔
    child s h (putTree f (putTree g r)) i ∨ child s h (putTree g r) i := by
  simp [gateAt,Syntax.tagAt,putTree,Syntax.sibling_eq]

theorem next :
    gateAt s h (putTree (.next c f) r) z y i j ↔
    query s h (c.toList ++ putTree f r) z y i (putTree f r).length (width s) := by
  simp [gateAt,Syntax.tagAt,putTree]

theorem always :
    gateAt s h (putTree (.always c f) r) z y i j ↔
    j = 0 ∨ (child s h (putTree f r) i ∧
      query s h (c.toList ++ putTree f r) z y i (putTree (.always c f) r).length (j-1)) := by
  simp [gateAt,Syntax.tagAt,putTree]

theorem untilEq :
    gateAt s h (putTree (.until c f g) r) z y i j ↔
    child s h (putTree g r) i ∨ (¬ j = 0 ∧ child s h (putTree f (putTree g r)) i ∧
      query s h (c.toList ++ putTree f (putTree g r)) z y i
        (putTree (.until c f g) r).length (j-1)) := by
  simp [gateAt,Syntax.tagAt,putTree,Syntax.sibling_eq]


theorem bothOr (n : Nat) (p : Prop) (q : Word → Word → Prop) :
    Both n (fun x y => p ∨ q x y) ↔ p ∨ Both n q := by
  by_cases h : p
  · simp only [h,true_or,fixed]
  · simp only [h,false_or]

theorem bothAnd (n : Nat) (p : Prop) (q : Word → Word → Prop) :
    Both n (fun x y => p ∧ q x y) ↔ p ∧ Both n q := by
  by_cases h : p
  · simp only [h,true_and]
  · simp only [h,false_and,fixed]

end ATL.Complexity.Implicit.Cells
