import ATL.Complexity.ATSWitnessRun

namespace ATL.Complexity.ATSOracleTape.WitnessTests
open Encoding ATSStack ATSVerifier.Family Witness

private def result (k : Nat) (q z : Word) (t : Nat := 512) : Option (Option Word) :=
  let p := Witness.program k
  let y := p.runFrom (entry k q z) t
  (p.answer y.control).map fun b => if b then some (y.stacks out) else none

private def q := [true,false,true,false]
private def w := [false,true,true,false,false,true]
private def z := [true,true,false]

#guard result 0 [] [] == some none
#guard result 1 q [true,true] == some none
#guard result 0 q [true,false] == some none
#guard result 0 q [false] == some (some (pair q []))
#guard result 0 [] [true,false,true] == some (some (pair [] [true]))
#guard result 0 q (pair [false,true] []) == some none
#guard result 1 q (pair w z) == some (some (pair q w))
#guard result 1 q (pair w []) == some (some (pair q w))
#guard result 1 q (pair (true::w) []) == some none
#guard result 2 q (pair (true::w) []) == some (some (pair q (true::w)))
#guard result 2 q (pair w z) 0 == none
#guard result 2 q (putHeader 20 w) == some none
#guard result 2 q (pair (List.replicate 36 false) z) ==
  some (some (pair q (List.replicate 36 false)))
#guard result 2 q (pair (List.replicate 37 true) z) == some none

example (k : Nat) (u v t : Word) (h : v.length ≤ (u.length+2)^k) :
    ∃ i ≤ (u.length+(pair v t).length+2)^(k+6),
      result k u (pair v t) i = some (some (pair u v)) := by
  obtain ⟨i,l,r⟩ := runs k u (pair v t)
  rw [show parse k u (pair v t) = some v from complete _ _ _ _ h] at r
  refine ⟨i,l,?_⟩
  simp only [result,r.1,Option.map_some,if_true,r.2]

example (k : Nat) (u v w : Word) (e : parse k u v = some w) :
    w.length ≤ (u.length+2)^k := sound e

end ATL.Complexity.ATSOracleTape.WitnessTests
