import ATL.Complexity.DoubleSweepTime

namespace ATL.Checks.DoubleSweepTime
open Complexity DoubleSweep

def codes : Codes (Fin 3) (Fin 2) (Fin 2) 3 2 2 :=
  ⟨Numbering.fin _,Numbering.fin _,Numbering.fin _⟩

/-- Flip every existing bit and append one fresh zero on each pass. -/
def sample (start : Fin 3) : Program (Fin 3) (Fin 2) (Fin 2) where
  start := start
  answer q := if q == 2 then some true else none
  input b := if b then 1 else 0
  send q a := (q,1-a)
  edge q := (q+1,0)
  back q a := (q,a)

def trial (start : Fin 3) (w : List Bool) : Bool :=
  let m := machine (sample start) codes
  let d := 2-start.val
  let t := cost w.length d
  let z := m.run w t
  let expected := w ++ (if d == 2 then [true,false] else if d == 1 then [false] else [])
  (List.range t).all (fun i => (m.observe w i).isNone) &&
    m.observe w t == some true && z.head == 0 &&
    (List.range expected.length).all (fun i =>
      let b := if d == 1 && i < w.length then !expected[i]! else expected[i]!
      let s := if d == 0 then Symbol.input b else store codes ((sample start).input b)
      z.tape i == s) && z.tape expected.length == .blank

#guard cost 0 0 == 0
#guard cost 0 2 == 6
#guard cost 4 2 == 22
#guard (List.finRange 3).all fun p =>
  [[],[true],[false],[true,false,true,false],[true,true,false]].all (trial p)

end ATL.Checks.DoubleSweepTime
