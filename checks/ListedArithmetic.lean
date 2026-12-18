import ATL.Encoding.ListedRegisterReader

/-! Compare the typed reader, the explicit digit path and the reference,
including all short prefixes, through the first nine-bit domain. -/
namespace ATL.Checks.ListedArithmetic
open Encoding Encoding.Listed.Wire.Pull Encoding.Listed.Wire.Pull.Arithmetic

theorem boundaries :
    Arithmetic.read 0 [false] = none ∧
    Arithmetic.read 1 [false,true] = some (0,[true]) ∧
    Arithmetic.read 1 [true] = none ∧
    Arithmetic.read 3 [true,true] = none ∧
    Arithmetic.read 4 [true,true,false] = some (3,[false]) ∧
    Arithmetic.read 5 [true,false,false,true] = some (4,[true]) ∧
    Arithmetic.read 5 [true,false] = none := by decide +kernel

theorem sweeps :
    (register 4 [true,true]).2 = 4 ∧
    (register 5 [true,false,false]).2 = 9 ∧
    observeField 3 [true,true] = (false,uniform 2) ∧
    observeField 3 [true] = (false,uniform 0) := by decide +kernel

abbrev Tally := Nat × Nat × Nat × Nat

def plus (x y : Tally) : Tally :=
  (x.1+y.1,x.2.1+y.2.1,x.2.2.1+y.2.2.1,x.2.2.2+y.2.2.2)

def test (q : Nat) (u : Word) (complete : Bool) : Tally :=
  let ref := readIndex q u
  let observed := observeField q u
  let result := (Local.idx q u).trace.out.1
  let expected := if complete then indexWidth q else 0
  if result != ref || observed != (ref.isSome,uniform expected) then (1,0,0,0)
  else if !complete then (0,1,0,0)
  else if accepts q u != ref.isSome ||
      Arithmetic.read q (u ++ [true,false]) != readIndex q (u ++ [true,false]) ||
      (register q u).2 != expected*expected ||
      visits q u > observed.2.reserve (expected+1) then (1,0,0,0)
  else if ref.isSome then (0,0,1,0) else (0,0,0,1)

def sweep (q : Nat) : Nat → Word → Tally
  | 0, u => test q u true
  | n+1, u => plus (test q u false)
    (plus (sweep q n (false :: u)) (sweep q n (true :: u)))

/-- info: (0, 43948, 33153, 11053) -/
#guard_msgs in
#eval (List.range 258).foldl (fun s q => plus s (sweep q (indexWidth q) [])) (0,0,0,0)

end ATL.Checks.ListedArithmetic
