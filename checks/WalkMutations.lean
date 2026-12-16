import ATL.Complexity.RowTraffic

/-! Small sensitivity check. One variant reads and discards a
successor on redirection. Its final banks alone cannot expose it. -/
open ATL.Complexity WordISA WalkCode

private def variant (k : Nat) (keep : Bool) (pc : PC) : Ins PC :=
  match k,pc with
  | 1,.first => .save .key (.reg .v) .row .proposal
  | 2,.advance => .jump .consume
  | 3,.target => .load .src .item (.reg .h) .last
  | 4,.recover => .load .u .ids (.reg .i) .next
  | 5,.last => .save .value (.reg .v) .row .advance
  | 6,.target => if keep then code true pc else .load .src .item (.reg .h) .last
  | 6,.last => if keep then code true pc else .save .value (.reg .v) .row .advance
  | _,_ => code keep pc

private def trial (k a : Nat) (keep : Bool) : IO (Bool × Bool) := do
  let row : EndpointLeaf.Row 2 := ⟨6,2,0,keep,#[1,0,0,1,1,0]⟩
  let d : PrefixMachine.Config 2 :=
    ⟨row,2,(fun j => if j == 2 then ⟨0,2,by decide⟩ else ⟨1,3,by decide⟩),2,a.testBit⟩
  let c : EndpointPair.Cursor := ⟨⟨fun _ => 41,fun _ => 42⟩,6⟩
  let mut z := encode d ⟨.down 2 0,fun j => (51+j,71+j),⟨c,0⟩⟩ zero
  let cpu := WordISA.machine (args d) (variant k keep)
  let mut reads := 0
  for _ in [:88*6] do
    if cpu.halt z then break
    reads := reads+WalkTraffic.reads (variant k keep z.pc)
    z := cpu.tick z
  let mut bad := !cpu.halt z || z.f.v != 0 || z.f.h != 6
  for i in [:6] do
    let v := 2+[0,i/3,i%3,i][a]!
    let target := if keep then [1,0,0,1,1,0][i]! else 0
    if EndpointSlice.atSlot z.m.input (12-i) != (0,v) ||
       EndpointSlice.atSlot z.m.input (6-i) != (v,target) then bad := true
  return (bad,reads != 6*keep.toNat)

def main : IO Unit := do
  for k in [:7] do
    let mut bad := 0
    let mut traffic := 0
    for a in [:4] do
      for b in [false,true] do
        let (x,y) ← trial k a b
        bad := bad+x.toNat
        traffic := traffic+y.toNat
    IO.println s!"variant={k} wrongOrLate={bad} readMismatch={traffic}"
    unless (if k == 0 then bad == 0 && traffic == 0
            else if k == 6 then bad == 0 && traffic == 4 else bad > 0) do
      throw (IO.userError "insensitive test")
