import ATL.Complexity.ATSTreeBound

namespace ATL.Complexity.ATSTree.Tests
open Encoding

private def p : InputFormula 3 3 := .atom 2
private def c : Vector Bool 3 := #v[true,false,true]
private def tree : InputFormula 3 3 :=
  .until c (.disj (.neg p) (.next #v[true,true,false] (.atom 1)))
    (.always #v[false,false,false] (.atom 0))
private def full := putTree tree []
private def invalid (w : Word) := (parse 3 3 w).out.isNone

#guard (parse 3 3 full).out == some (tree,[])
#guard (parse 3 3 (full ++ full)).out == some (tree,full)
#guard (known 3 3 (2*full.length) (full ++ full)).out == some (tree,full)
#guard (known 3 3 (2*full.length) (full ++ full)).cost ==
  (known 3 3 full.length full).cost
#guard (known 3 3 3 full).out.isNone
#guard (List.range full.length).all (fun n => invalid (full.take n))
#guard invalid []
#guard invalid [true,false]
#guard invalid [true,true,false]
#guard invalid [true,true,true]
#guard invalid [false,false,false,true,true]
#guard invalid [false,true,true,true,false]
#guard invalid ([false,true,false] ++ putTree p [])
#guard invalid ([true,false,true] ++ c.toList ++ putTree p [])
#guard (parse 0 0 [false,false,false,false]).out.isNone
#guard (parse 0 1 [false,true,true,false,false,false,false]).out ==
  some (.next #v[] (.atom 0),[])
#guard (parse 3 3 (putTree p [])).cost == 105
#guard (parse 3 3 [true,true,true]).cost == 27
#guard (parse 10000 3 [false,true,true,true]).cost == 74

example {k p : Nat} (f : InputFormula k p) (u : Word) :
    (parse k p (putTree f u)).out = some (f,u) := roundTrip _ _ _ _

example (k p n : Nat) (w : Word) :
    (known k p n w).cost ≤ 32*w.length+16 := by
  cases h : (known k p n w).out with
  | none => exact known_failure _ _ _ _ h
  | some v =>
    obtain ⟨f,r⟩ := v
    have := known_success _ _ _ _ h
    omega

example {k p : Nat} (f : InputFormula k p) (w : Word) (b : Bool) (r : Word)
    (h : w ++ b :: r = putTree f []) : (parse k p w).out = none := by
  cases e : (parse k p w).out with
  | none => rfl
  | some v =>
    obtain ⟨g,u⟩ := v
    rw [(exactRead ..).mp e,← putTree_append] at h
    have a := roundTrip k p g (u ++ b :: r)
    rw [h,roundTrip] at a
    have t := (Prod.mk.inj (Option.some.inj a)).2
    simp at t

end ATL.Complexity.ATSTree.Tests
