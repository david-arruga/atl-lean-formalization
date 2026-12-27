import ATL.Complexity.ATSCellComplete
import ATL.Complexity.ATSOracleRelease

/-! A second, explicitly distinguished binary convention with
strategic Release. The listed frame and six structural tags are
unchanged. In this convention alone a binary strategic node with
a disjunction at the head of its left operand means Release.
Canonical wrappers keep every operand available in either case. -/
namespace ATL.Complexity.ATSWide
open Encoding
variable {k p : Nat}

inductive Tree (k p : Nat) where
  | atom (a : Fin p)
  | neg (f : Tree k p)
  | disj (f g : Tree k p)
  | next (c : Vector Bool k) (f : Tree k p)
  | always (c : Vector Bool k) (f : Tree k p)
  | «until» (c : Vector Bool k) (f g : Tree k p)
  | release (c : Vector Bool k) (f g : Tree k p)

def marked : InputFormula k p → Bool
  | .disj _ _ => true
  | _ => false

def bottom (a : Fin p) : InputFormula k p := .neg (.disj (.atom a) (.neg (.atom a)))

def pack (a : Fin p) : Tree k p → InputFormula k p
  | .atom x => .atom x
  | .neg f => .neg (pack a f)
  | .disj f g => .disj (pack a f) (pack a g)
  | .next c f => .next c (pack a f)
  | .always c f => .always c (pack a f)
  | .until c f g => .until c (.neg (.neg (pack a f))) (pack a g)
  | .release c f g => .until c (.disj (bottom a) (pack a f)) (pack a g)

def price (w : Nat) : Tree k p → Nat
  | .atom _ => 3+w
  | .neg f => 3+price w f
  | .disj f g => 3+price w f+price w g
  | .next _ f | .always _ f => 3+k+price w f
  | .until _ f g => 3+k+6+price w f+price w g
  | .release _ f g => 3+k+(18+2*w)+price w f+price w g

theorem payload (a : Fin p) (f : Tree k p) (w : Nat) :
    (pack a f).payloadBits w = price w f := by
  induction f <;> simp only [pack,bottom,price,InputFormula.payloadBits, *] <;> omega

theorem length (a : Fin p) (f : Tree k p) (r : Word) :
    (putTree (pack a f) r).length = price (indexWidth p) f + r.length := by
  rw [putTree_length,payload]

end ATL.Complexity.ATSWide
