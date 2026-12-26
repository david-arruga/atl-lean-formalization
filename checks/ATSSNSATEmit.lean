import ATL.Complexity.ATSSNSATEmit

/-! Compare the counted emitter to the numbered directory itself.
The game has an answer challenge, a repeated local variable,
a negation of the earlier answer and an out-of-range challenge. -/
namespace ATL.Complexity.ATSSNSAT.Emit.Tests
open Encoding

private def two : Instance 1 1 2 where
  clause r _ _ :=
    if r.val = 0 then (.inl 0,true) else (.inr 0,false)
  earlier := by
    intro r j i t e
    split at e
    · contradiction
    · cases e
      change 0 < r.val
      omega
  positive := by decide

private def noneAsked : Instance 0 1 0 :=
  ⟨fun r => Fin.elim0 r,fun r => Fin.elim0 r,by decide⟩

private def direct {m n p : Nat} (x : Instance m n p) :=
  ((Listed.Wire.row (players m p).length 2 (states n p).length
    (by decide)).directory (states n p).length).bits (directory x).row

#guard (rows noneAsked).out == []
#guard (rows noneAsked).cost == 13
#guard (rows noneAsked).out == direct noneAsked
#guard (points 1 2).length == 22
#guard ((selected two (.root 1) none (.inr 0)).1.map Fin.val) == [0,2]
#guard (selected two (.root 1) none (.inr 0)).2 == 127*22+2+12
#guard ((selected two (.root 1) none (.inr 1)).1.map Fin.val) == List.range' 14 8
#guard ((selected two (.negative 1) none (.inl 0)).1.map Fin.val) == [12]
#guard (labels two (.middle 0)).out == [true,false]
#guard (labels two (.pattern 1 0 (fun _ => false))).out == [false,true]
#guard (labels two (.pattern 1 0 (fun _ => true))).out == [false,false]
#guard (rows two).out == direct two
#guard (rows two).cost ≤ tableCost 4 5 22 5
#guard (rows two).cost ≤ budget 1 1 2

example : (rows two).out.length ≤ budget 1 1 2 :=
  Nat.le_trans (rows two).paid (rows_bound two)

end ATL.Complexity.ATSSNSAT.Emit.Tests
