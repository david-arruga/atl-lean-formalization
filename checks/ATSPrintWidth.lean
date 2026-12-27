import ATL.Complexity.ATSPrintWidth

namespace ATL.Complexity.ATSPrintWidth.Tests
open Encoding ATSStack ATSPrintIndex

private def check (seq : Bool) {k p N : Nat} (x : Listed.Row k p N) : Bool :=
  let P := program seq
  let s := rowInput x
  let t := P.runFrom ⟨P.start,initial s.reverse⟩ (3*s.length+3)
  P.answer t.control == some true && t.stacks .width == unary k &&
    t.stacks .pred == unary (k-1) && t.stacks .tmp == [] && t.stacks .src == []

private def empty : Listed.Row 0 0 0 where
  labels := #v[]
  moves _ := [[]]
  positive _ := by decide

private def zero : Listed.Row 0 2 0 where
  labels := #v[true,false]
  moves _ := [[]]
  positive _ := by decide

private def single : Listed.Row 1 1 1 where
  labels := #v[false]
  moves _ := [[]]
  positive _ := by decide

private def pair : Listed.Row 2 1 2 where
  labels := #v[true]
  moves _ := [[0,1],[],[1,0]]
  positive _ := by decide

private def triple : Listed.Row 3 2 2 where
  labels := #v[false,true]
  moves i := if i.val = 1 then [[],[]] else [[1,0,1],[]]
  positive i := by split <;> decide

private def many : Listed.Row 8 3 1 where
  labels := #v[true,true,false]
  moves _ := [[0]]
  positive _ := by decide

#guard check false empty
#guard check true zero
#guard check false single
#guard check false pair
#guard check true triple
#guard check true many

example {k N : Nat} (seq : Bool) (x : Listed.Row k (if seq then 2 else 1) N) :
    let P := program seq
    ∃ y, P.Path ⟨P.start, initial (rowInput x).reverse⟩ (10*((rowInput x).length+1)) y ∧
      P.answer y.control = some true ∧ y.stacks .width = unary k ∧ y.stacks .pred = unary (k-1) :=
  path seq x

example : Nonempty (Listing Label) := ⟨inferInstance⟩
example : Nonempty (Listing Pin) := ⟨inferInstance⟩

end ATL.Complexity.ATSPrintWidth.Tests
