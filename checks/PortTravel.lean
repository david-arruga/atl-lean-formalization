import ATL.Complexity.PortPrefix

namespace ATL.Complexity.StackPort.Travel
open ATSStack Transducer

-- Scan to the right marker and back, echoing bits on both passes.
-- Write a work symbol per bit on the way out and check it on return.
def echo : Transducer 4 2 where
  start := 0
  halt q := decide (q = 2)
  transition q i s :=
    match i with
    | .left => if q = 0 then ⟨0,.right,.blank,.stay,none⟩
      else ⟨2,.left,.blank,.left,none⟩
    | .right => ⟨1,.left,.blank,.left,none⟩
    | .bit b =>
      let letter : Symbol 2 := .work (if b then 1 else 0)
      if q = 0 then ⟨0,.right,letter,.right,some b⟩
      else if s = letter then ⟨1,.left,.blank,.left,some b⟩
      else ⟨3,.stay,.blank,.stay,none⟩

def check (w : List Bool) : Bool :=
  let t := 2*w.length+3
  let y := (program echo).runFrom (start echo w) t
  (program echo).answer y.control == some true &&
    y.stacks (.inl false) == [] && y.stacks (.inl true) == w &&
    y.control.2.1 && y.stacks (.inr (.inl (false,none))) == [] &&
    (y.stacks (.inr (.inr ()))).reverse == echo.output w t &&
    echo.output w t == w ++ w.reverse

#guard check []
#guard check [false]
#guard check [true]
#guard check [true,false]
#guard check [false,true,true,false,false]
#guard check [true,false,true,false,true,true]

end ATL.Complexity.StackPort.Travel
