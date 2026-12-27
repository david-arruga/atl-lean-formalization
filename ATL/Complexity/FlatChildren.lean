import ATL.Complexity.FlatNames

/-! Local certificate equations read the two daughter addresses without a recursive evaluator. -/
namespace ATL.Complexity.FlatSAT
open Encoding ATSClauses

variable {k p : Nat}
open ATSPromise.Syntax

def value (p : Nat) (x u : Word) := ATSCell.bit x (p+u.length) = true

def law (k p : Nat) (x u : Word) :=
  (tagAt false false false u → (value p x u ↔
    ATSCell.bit x (ATSPromise.Destination.decodedValue p (u.drop 3)) = true)) ∧
  (tagAt false false true u → (value p x u ↔ ¬ value p x (u.drop 3))) ∧
  (tagAt false true false u → (value p x u ↔
    value p x (u.drop 3) ∨ value p x (sibling k p (u.drop 3))))

def coherent (k p : Nat) (w x : Word) := every k p w (law k p x)

theorem atomLaw (a : Fin p) (x r : Word) :
    law k p x (putTree (.atom a : Tree k p) r) ↔
      (value p x (putTree (.atom a : Tree k p) r) ↔ ATSCell.bit x a.val = true) := by
  simp [law,putTree,tagAt,ATSCell.indexValue]

theorem negLaw (f : Tree k p) (x r : Word) :
    law k p x (putTree (.neg f) r) ↔
      (value p x (putTree (.neg f) r) ↔ ¬ value p x (putTree f r)) := by
  simp [law,putTree,tagAt]

theorem disjLaw (f g : Tree k p) (x r : Word) :
    law k p x (putTree (.disj f g) r) ↔
      (value p x (putTree (.disj f g) r) ↔
        value p x (putTree f (putTree g r)) ∨ value p x (putTree g r)) := by
  simp [law,putTree,tagAt,sibling_eq]

end ATL.Complexity.FlatSAT
