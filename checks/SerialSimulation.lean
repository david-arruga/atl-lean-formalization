import Lean
import ATL.Complexity.SerialWriter

/-! Supplemental execution test. Follow the symbolic controls before
their finite numbering, with the same issue and step functions as in
the compiler. Fuel is only a test limit. A timeout counts as a failure. -/
namespace ATL.Complexity.Serial.Simulation
open Encoding
def trace (q : Prog) (w : Word) (fuel : Nat) : Nat × Word × Nat := Id.run do
  let mut c : Site w := ⟨.boot q,0,0,fun _ => blank⟩
  let mut v := []
  let mut hi := 1
  for i in [:fuel] do
    if final c.pc then return (i,v.reverse,hi)
    let e := issue c.pc (Transducer.read w c.pos) (c.tape c.j)
    c := step c e
    hi := max hi (c.j+1)
    if let some a := e.act.emit then v := a :: v
  return (fuel,[],0)
def words : Nat → List Word
  | 0 => [[]]
  | n+1 => (words n).flatMap fun w => [false :: w,true :: w]

def agreeAll (w : Word) (q : Prog) (f : SerialMaps.Output) : Bool :=
  let fuel := 400*w.length+200
  let (ticks,bits,cells) := trace (program q) w fuel
  ticks < fuel && cells > 0 && cells ≤ 3*(w.length+2).log2 && bits == SerialMaps.translate f w

def suite (ws : List Word) : Nat × Nat :=
  (ws.length,(ws.filter fun w => !(agreeAll w (writeWide 3) (SerialMaps.wide 3) &&
    agreeAll w writeTight SerialMaps.padded && agreeAll w (writeWide 1) (SerialMaps.wide 1))).length)
def validWord (n : Nat) : Word :=
  let g : HardLogic.F (n+1) := .atom ⟨n,by omega⟩
  let h := (List.range 10).foldl (fun f _ => .disj (.neg (.always .all g)) (.next .all f)) g
  SerialHardness.code h

open Lean in
run_cmd do
  let short := suite ((List.range 15).flatMap words)
  let long := suite ((List.range 34).flatMap fun n =>
    let w := validWord n
    [w, w.dropLast, w ++ [false], w ++ [true], w.reverse])
  unless short == (32767,0) && long == (170,0) do
    throwError "Serial execution failed. Short {short.2}, long {long.2}"
  IO.println "Passed 32,767 short and 170 longer inputs for each of three writers."
end ATL.Complexity.Serial.Simulation
