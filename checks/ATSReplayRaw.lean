import ATL.Complexity.ATSReplayRawRun

namespace ATL.Complexity.ATSOracleTape.RawTests
open Encoding Raw

private def result (d : Nat) (u : Word) (t : Nat := 128) :
    Option (Word × Word × Word × Word) :=
  let p := Raw.program d
  let y := p.run u t
  if p.answer y.control == some true then
    some (y.stacks .word, y.stacks .prior, y.stacks .cert, y.stacks .fuel)
  else none

private def rejected (d : Nat) (u : Word) :=
  (Raw.program d).observe u 128 == some false

-- No delimiter, truncated payload, and failure in either mask.
#guard rejected 0 []
#guard rejected 0 [true,true,true]
#guard rejected 0 [true,true,false,true]
#guard rejected 0 [false,false]
#guard rejected 0 [false,true,true,false,false]
#guard rejected 0 [false,false,false,true]
#guard rejected 1 [false,true,false,true,false,false,false,false]
-- The first absent bit wins, even with a later presence bit.
#guard result 0 [false,false,true,true,true] == some ([],[],[],[true])
#guard result 0 [false,true,false,false,true,true] == some ([],[false],[true],[true])
#guard result 1 [false,true,false,true,true,false,true,false,true,true,false] ==
  some ([],[false],[true,false],[true,true])

private def w := [true,false,true,false]
private def z := [false,true,false]
private def replies {k : Nat} (i : Fin k) := i.val % 3 == 1

#guard result 0 (ATSSequential.input w replies (5 : Fin 6) z) ==
  some (w,[false,true,false,false,true],z,[true])
#guard result 1 (ATSSequential.input w replies (0 : Fin 36) z) 512 ==
  some (w,[],z,List.replicate 6 true)
#guard result 2 (ATSSequential.input w replies (7 : Fin 216) z) 2048 ==
  some (w,[false,true,false,false,true,false,false],z,List.replicate 36 true)

example (d : Nat) (u : Word) (e : decode (d+1) u = none) :
    ∃ t ≤ (u.length+2)^(d+6), (Raw.program d).observe u t = some false := by
  obtain ⟨t,l,h⟩ := runs d u
  rw [read_eq,e] at h
  exact ⟨t,l,h⟩

example (d : Nat) (u : Word) (h : History (d+1)) (e : decode (d+1) u = some h) :
    ∃ t ≤ (u.length+2)^(d+6), (Raw.program d).observe u t = some true ∧
      ((Raw.program d).run u t).stacks .prior = (List.ofFn h.answers).take h.index.val ∧
      ((Raw.program d).run u t).stacks .fuel = List.replicate ((h.word.length+2)^d) true := by
  obtain ⟨t,l,r⟩ := runs d u
  rw [read_eq,e] at r
  exact ⟨t,l,r.1,r.2.2.1,r.2.2.2.2⟩

example (s : Nat) (u : Word) (h : History s) (e : decode s u = some h) :
    2*h.word.length+1+2*(h.word.length+2)^s+h.cert.length = u.length := by
  have a : read s u = some (project h) := by rw [read_eq,e]; rfl
  exact (fits a).1

end ATL.Complexity.ATSOracleTape.RawTests
