import ATL.Complexity.ATSSNSATInputPrefix

/-! Source tests include both values of the last answer and two
different index widths in the same game. Validation must visit the
last literal of a clause even when the first two are satisfiable. -/
namespace ATL.Complexity.ATSSNSAT.Input.Tests
open Encoding

private def two (b : Bool) : Instance 3 1 2 where
  clause r _ _ :=
    if r.val = 0 then (.inl 2,true) else (.inr 0,b)
  earlier := by
    intro r j i t e
    split at e
    · contradiction
    · cases e
      change 0 < r.val
      omega
  positive := by decide

private def sample (b : Bool) : Data := ⟨3,1,2,two b,by decide⟩
private def raw (m n p : Nat) (w : Word) : Word :=
  putHeader m (putHeader n (putHeader p w))
private def bad (r : Fin 2) (u : Fin 2) : Word :=
  raw 3 1 2 ((matrix 3 1 2).bits fun i _ j =>
    if i = r ∧ j = 2 then (.inr u,true) else (.inl 2,true))
private def reject (w : Word) := (parse w).out.isNone

#guard literalBits (m:=3) (p:=2) (.inl 2,true) == [false,true,false,true]
#guard literalBits (m:=3) (p:=2) (.inr 0,false) == [true,false,false]
#guard (encode (sample false)).length == 30
#guard (parse (encode (sample true))).out.map encode == some (encode (sample true))
#guard (parse (encode (sample false))).out.map encode == some (encode (sample false))
#guard !(reject (bad 1 0))
#guard reject (bad 0 0)
#guard reject (bad 1 1)
#guard reject (bad 0 1)
#guard reject []
#guard reject [true,true,true]
#guard reject (putHeader 3 [true,true])
#guard reject (putHeader 3 (putHeader 1 [true]))
#guard reject (raw 1 0 2 [])
#guard reject (raw 1 1 0 [])
#guard reject (raw 0 1 1 (List.replicate 9 false))
#guard reject (raw 3 1 1 ([false,true,true,false] ++ List.replicate 8 false))
#guard (readLiteral 3 2 [false,true,true,false]).out.isNone
#guard (readLiteral 2 3 [true,true,true,false]).out.isNone
#guard (readLiteral 3 2 [false,true,false]).out.isNone
#guard (readLiteral 3 2 [true,false]).out.isNone
#guard reject ((encode (sample true)).take 29)
#guard reject (encode (sample false) ++ [false])
#guard reject (encode (sample true) ++ encode (sample true))
#guard (parse (bad 0 1)).cost ≤ budget (bad 0 1).length

#guard (parse (encode (sample false))).cost ≤ 126*30+86
#guard (parse (bad 0 1)).cost ≤ 126*(bad 0 1).length+86
#guard (parse (raw 1 101 101 [])).cost ≤ 126*206+86
#guard (List.range 30).all fun k => reject ((encode (sample true)).take k)

example : Yes (encode (sample true)) := (yes_encode _).mpr (by unfold ATSSNSAT.Yes; decide)
example : ¬ Yes (encode (sample false)) := mt (yes_encode _).mp (by unfold ATSSNSAT.Yes; decide)

example : ∀ s : Word, s ≠ [] → (parse (encode (sample true) ++ s)).out = none :=
  fun _ hs => reject_extension _ hs

example (w : Word) (d : Data) (h : (parse w).out = some d) :
    d.m+d.n+d.p+3+9*(d.n*d.p) ≤ w.length := minimum h

end ATL.Complexity.ATSSNSAT.Input.Tests
