import ATL.Complexity.ImplicitEvalRun

/-! Each live boundary produces one operator or one resolved literal.
Only atom tokens use the result of reading an address and an action. -/
namespace ATL.Complexity.Implicit.Evaluate
open Encoding Guarded

open ATSPromise ATSRetained.Family Listed.Certificate
variable {k : Nat}

def assignment (v : Fin k → Nat) := bits (pack v)

def leaf (k : Nat) (a w : Word) :=
  Guess.value a (Destination.decodedValue k w) == Count.amount (w.drop (indexWidth k))

theorem resolveLeaf (v : Fin k → Nat) (i : Fin k) (t : Nat) (r : Word) :
    leaf k (assignment v) (putIndex i (putHeader t r)) = (v i == t) := by
  have e : Destination.result k (putIndex i (putHeader t r)) = some (i,putHeader t r) := by
    apply ((Listed.Field.dest k).exactRead ..).mpr
    change putIndex i _ = putIndex i [] ++ _
    rw [← putIndex_append,List.nil_append]
  simp only [leaf,Destination.decodedValue,e,Destination.remaining e,
    (Count.fields (readHeader_putHeader t r)).1,assignment,Guess.invert]

def piece (k : Nat) (a w : Word) : Word :=
  if w[0]?.getD false then [true,true,false]
  else if w[1]?.getD false then
    if w[2]?.getD false then [false,true,false] else [false,false]
  else if w[2]?.getD false then [leaf k a (w.drop 3),true] else [true,true]

theorem emitPiece {X : Type} {C : Context X} {k : X → Nat} {w a : X → Word}
    (b : Num C k) (hp : ∀ x, 0 < k x) (h : Emit C a) (g : Emit C w) :
    Emit C (fun x => piece (k x) (a x) (w x)) := by
  have atBit (i : Nat) := ATSRetained.Family.lookup g (constant C i) (fun u => u.getD false)
  obtain ⟨_,i,r⟩ := Destination.read b hp (ATSCell.cut (constant C 3) g)
  have l := equal (Guess.read h i) (Count.read r).2.2.1
  exact branch (atBit 0) (fixed _ [true,true,false])
    (branch (atBit 1) (branch (atBit 2) (fixed _ [false,true,false]) (fixed _ [false,false]))
      (branch (atBit 2) (append l (letter _ true)) (fixed _ [true,true])))

end ATL.Complexity.Implicit.Evaluate
