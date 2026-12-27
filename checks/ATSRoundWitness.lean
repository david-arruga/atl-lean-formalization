import ATL.Complexity.ATSRoundWitnessProjection

namespace ATL.Complexity.ATSRoundWitness.Tests
open Encoding ATSStack ATSVerifier.Family

-- A verifier reading the final bit. The empty original word with
-- a nonempty certificate distinguishes appending from prepending.
private def M : Machine 4 0 where
  start := 0
  answer q := if q.val < 2 then none else some (q.val == 3)
  transition q s := match s with
    | .input b => ⟨if b then 1 else 0,s,.right⟩
    | _ => ⟨if q.val == 1 then 3 else 2,s,.stay⟩

private def result (k : Nat) (u z : Word) (t : Nat := 512) :=
  (program M k).observe (pair u z) t
private def request := pair [true,false] [true,true,false,false]
private def full := [true,false,true,true]

#guard (program M 0).observe [] 1 == some false
#guard (program M 1).observe [true,false] 3 == some false
#guard result 0 [] [true] == some false
#guard result 0 [true] [true] == some false
#guard result 0 [true,false] [true] == some false
#guard result 0 [false] [true] == some true
#guard result 0 [false] [false] == some false
#guard result 0 [false] [] == some false
#guard result 0 [false] [true,true] == some false
#guard result 1 request full == some true
#guard result 1 request [true,true,true,false] == some false
#guard result 1 request [true,true,true] == some false
#guard result 1 request (true::full) == some false
#guard result 2 request (List.replicate 16 true) == some true
#guard result 2 request (List.replicate 15 true) == some false
#guard result 2 request (List.replicate 17 true) == some false

private def w := [true,false,true]
private def a (i : Fin 5) := i.val % 2 == 0
private def ask := ATSSequential.input w a 3 []
#guard result 1 ask [false,false,true,false,true] == some true
#guard result 1 ask [false,false,true,false,false] == some false
#guard result 1 ask [true,true,true,true] == some false

example (V : Language) (h : InP V) : Bounded.Verifiable (fun u => oracle V 2 u = true) :=
  verifiable h 2

example (V : Language) :
    oracle V 1 ask = true ↔ ∃ z : Word, z.length = 5 ∧ V (ATSSequential.input w a 3 z) :=
  exact_query V 1 1 w a 3

example (V : Language) (k : Nat) : oracle V k [true,false] = false := by
  apply Bool.eq_false_iff.mpr
  rw [Ne,oracle_iff]
  rintro ⟨z,h,_⟩
  have t := (valid_header k 1 [] z).mp h
  exact Nat.not_succ_le_zero _ t.1

end ATL.Complexity.ATSRoundWitness.Tests
