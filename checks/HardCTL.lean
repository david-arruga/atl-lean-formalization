import ATL.Complexity.HardFragment

open ATL ATL.Complexity HardReduction HardAddress

def halt (b : Bool) : Machine 1 0 :=
  ⟨0,fun _ => some b,fun _ z => ⟨0,z,.stay⟩⟩

example (b : Bool) (w : List Bool) :
    CTL.FiniteSatisfiable (encode (halt b) w 0) ↔ b = true := by
  have h : (halt b).DecidesWithin (fun _ => b = true) (fun _ => 0) :=
    fun _ => ⟨0,Nat.le_refl _,b,by rw [Machine.firstHalt_zero]; rfl,Iff.rfl⟩
  exact transfer _ h w 0 (Nat.zero_le _)

def countFragment {p : Nat} : HardLogic.F p → Option Nat
  | .atom _ => some 1
  | .neg f | .next .all f | .always .all f => (countFragment f).map Nat.succ
  | .disj f g => do return (← countFragment f) + (← countFragment g) + 1
  | _ => none

def main : IO Unit := do
  for d in [:9] do
    let m := 2^(d+2)
    for x in [:m] do
      for j in [:d+2] do
        unless bit x j .left == ((x+m-1)%m).testBit j &&
          bit x j .center == x.testBit j &&
          bit x j .right == ((x+1)%m).testBit j do
          throw (IO.userError s!"offset failure {d} {x} {j}")
    IO.println s!"clock bits={d} addresses={m}"
  for w in [[],[true],[false,true,false]] do
    for b in [true,false] do
      let some k := countFragment (encode (halt b) w 0) | throw (IO.userError "outside fragment")
      IO.println s!"input={w} halt={b} nodes={k}"
