import ATL.Complexity.HardDeadline

/-! Relate the loop trace to the original syntax, including the three
negation bits before the second operand of the outer conjunction. -/
namespace ATL.Complexity.HardDeadlineWord
open HardLogic HardNames HardField HardRules HardDouble Encoding HardDeadline
variable {n a p : Nat}

theorem atom (v : Fin p) (tail : Word) :
    putTree (CTL.Formula.atom v).toInput tail = HardAtom.bits v ++ tail := by
  simp only [CTL.Formula.toInput,putTree,HardAtom.bits,List.append_assoc,
    ← putIndex_append,List.nil_append]
  rfl

theorem allBits (f : Field p) (d : Nat) (js : List Nat) (lt : ∀ j ∈ js, j < d) (tail : Word) :
    putTree (every (f 0) js (fun j => literal (f j) ((Circular.horizon d).testBit j))).toInput tail =
      js.flatMap (fun j => chunk (f j)) ++ ending (f 0) ++ tail := by
  induction js with
  | nil =>
    change orBits ++ putTree (CTL.Formula.atom (f 0)).toInput
      (negBits ++ putTree (CTL.Formula.atom (f 0)).toInput tail) = _
    simp only [atom,ending,List.flatMap_nil,List.nil_append,List.append_assoc]
  | cons j js ih =>
    have yes : literal (f j) ((Circular.horizon d).testBit j) = .atom (f j) := by
      simp [literal,Circular.horizon,lt j (by simp)]
    let rest := every (f 0) js (fun j => literal (f j) ((Circular.horizon d).testBit j))
    change putTree (both (literal (f j) ((Circular.horizon d).testBit j)) rest).toInput tail = _
    rw [yes,HardFirstAtom.conjunction,atom]
    have neg : putTree (CTL.Formula.neg rest).toInput tail = negBits ++ putTree rest.toInput tail := rfl
    rw [neg,show putTree rest.toInput tail = _ from ih (fun x hx => lt x (by simp [hx]))]
    simp only [List.flatMap_cons,chunk,List.append_assoc]

def lead := HardFirstAtom.introBits
def word (n a k : Nat) (w : Word) :=
  HardHeader.bits n a k w.length ++ (lead ++ HardDeadline.bits n a k w ++ negBits)

theorem split (M : Machine n a) (k : Nat) (w : Word) :
    ∃ tail, HardWriter.target M k w = word n a k w ++ tail := by
  let d := span k w.length
  let N := names n a d
  let g := both (accepting M N) (ag (rule M N d w))
  rw [HardHeader.target]
  refine ⟨putTree g.toInput [],?_⟩
  change HardHeader.bits n a k w.length ++
    putTree (both (equals N.time d (Circular.horizon d)) g).toInput [] = _
  rw [HardFirstAtom.conjunction,equals,allBits _ _ _ (by simp)]
  have neg : putTree (CTL.Formula.neg g).toInput [] = negBits ++ putTree g.toInput [] := rfl
  rw [neg]
  simp only [word,lead,HardDeadline.bits,List.append_assoc]
  rfl

end ATL.Complexity.HardDeadlineWord
