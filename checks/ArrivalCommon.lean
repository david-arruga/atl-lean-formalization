import ATL.Encoding.ArrivalCommonSharp

/-! All two-state, two-player menus of sizes one and two. The two
bits per state set the menu sizes independently. -/
namespace ATL.Checks.ArrivalCommon
open Encoding Encoding.Listed Encoding.Listed.Forward

def game (mask table : Nat) : Bare.Game where
  players := ⟨2,by decide⟩
  states := ⟨2,by decide⟩
  atoms := ⟨1,by decide⟩
  start := 1
  rows s := {
    labels := #v[decide (s.val = 1)]
    menus := fun a => ⟨if mask.testBit (2*s.val+a.val) then 2 else 1,by split <;> decide⟩
    next := fun j => if table.testBit (4*s.val+2*(j 0).val+(j 1).val) then 1 else 0 }

def trial (mask table : Nat) : Bool := Id.run do
  let g := game mask table
  let d := Common.compact g
  let input := Common.encode d
  let some (out,tail) := Common.read (input ++ [true,false]) | return false
  let expected := (List.range 2).map fun s =>
    let a := (mask.testBit (2*s)).toNat + (mask.testBit (2*s+1)).toNat
    (2-a, (a + (if a < 2 then 1 else 0))*2^a)
  return tail == [true,false] && Bare.encode (Common.restore out) == Bare.encode (Bare.table g) &&
    Common.localRefs d == (expected.map Prod.fst).sum &&
    Common.memberships d == (expected.map Prod.snd).sum &&
    (Common.read input.dropLast).isNone

/-- info: true -/
#guard_msgs in
#eval (List.range 16).all fun m => (List.range 256).all (trial m)

/-- info: true -/
#guard_msgs in
#eval (List.range 10).all fun n =>
  let g := Wire.Pull.Project.Expand.Full.exampleGame (n+1)
  let d := Common.compact g
  Common.localRefs d == n+1 && Common.memberships d == 2*(n+2) &&
    (Bare.expand (Common.restore d)).memberships == (n+3)*(n+2)^2

/-- info: true -/
#guard_msgs in
#eval (List.range 7).all fun n =>
  let g := Common.family n
  let d := Common.compact g
  Common.N g == 4*n+10+2^n && Common.localRefs d == 1 &&
    Common.memberships d == (n+1)*2^n && d.states.val == 1+2^n

end ATL.Checks.ArrivalCommon
