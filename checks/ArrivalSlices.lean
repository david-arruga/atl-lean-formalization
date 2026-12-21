import ATL.Encoding.ArrivalBitEndpoint
import ATL.Encoding.ArrivalSeparation

namespace ATL.Checks.ArrivalSlices
open Encoding Encoding.Listed Encoding.Listed.Forward

/-- Six successors, in table order, with unequal menu shapes. -/
def game (f : Fin 6 → Fin 3) : GameInput where
  players := ⟨2,by decide⟩
  states := ⟨3,by decide⟩
  atoms := ⟨2,by decide⟩
  start := 2
  rows s :=
    if s = 0 then {
      labels := #v[true,false]
      menus := fun a => if a = 0 then ⟨2,by decide⟩ else ⟨1,by decide⟩
      next := fun j => f ⟨(j 0).val,by have h : (j 0).val < 2 := (j 0).isLt; omega⟩ }
    else if s = 1 then {
      labels := #v[false,true]
      menus := fun a => if a = 1 then ⟨3,by decide⟩ else ⟨1,by decide⟩
      next := fun j => f ⟨2+(j 1).val,by have h : (j 1).val < 3 := (j 1).isLt; omega⟩ }
    else {
      labels := #v[true,true]
      menus := fun _ => ⟨1,by decide⟩
      next := fun _ => f 5 }
  formula := .until #v[true,false] (.atom 0) (.always #v[false,true] (.atom 1))

/- For shapes (2,1), (1,3), (1,1), the three lists of encoded profiles
occupy 5, 9 and 2 bits. The respective comparison totals are 10, 26
and 3, counting early mismatch at the first excess unary digit. -/
def trial (n : Nat) : Bool := Id.run do
  let f := fun i : Fin 6 => (⟨(n / 3^i.val)%3,by omega⟩ : Fin 3)
  let g := game f
  let w := encodeGame g
  let (some v,c,r) := Slices.report w | return false
  let (some v₂,written,visited) := ActionBits.report w | return false
  let some t := Shared.decode v | return false
  let refs := (List.finRange t.states.val).map fun i => (t.ref i).val
  return v == v₂ && written == 16 && visited == 39 && c == 14 && r == 32 && t.start.val == 2 && t.states.val == 9 &&
    refs == [0,1,2] ++ (List.finRange 6).map (fun i => (f i).val) &&
    Shared.write w == some v && Cache.report w == (some v,c,r) &&
    (Slices.report w.dropLast) == (none,0,0) && Slices.report (w ++ [true]) == (none,0,0)

/-- info: true -/
#guard_msgs in
#eval (List.range 729).all trial

def allShort : Nat → Word → Bool
  | 0,w => Slices.report w == Cache.report w && (ActionBits.report w).1 == (Slices.report w).1
  | n+1,w => Slices.report w == Cache.report w && (ActionBits.report w).1 == (Slices.report w).1 &&
    allShort n (false::w) && allShort n (true::w)

/-- info: true -/
#guard_msgs in
#eval allShort 12 []

/-- Every singleton profile is compared at all k coordinates. -/
def singleton (k : Nat) : GameInput where
  players := ⟨k+1,Nat.succ_pos _⟩
  states := ⟨1,by decide⟩
  atoms := ⟨1,by decide⟩
  start := 0
  rows _ := { labels := #v[false], menus := fun _ => ⟨1,by decide⟩, next := fun _ => 0 }
  formula := .atom 0

/-- info: true -/
#guard_msgs in
#eval (List.range 64).all fun n =>
  let (v,c,r) := Slices.report (encodeGame (singleton n))
  let (v₂,written,visited) := ActionBits.report (encodeGame (singleton n))
  v == v₂ && written == n+1 && visited == r && v.isSome && c == n+2 && 2*r == (n+1)*(n+2)

/-- info: true -/
#guard_msgs in
#eval (List.range 17).all fun n =>
  let (v,c,r) := Slices.report (encodeGame (Diagonal.game n))
  let m := n+1
  v.isSome && c == 2*m && 2*r == m*(m*(m+1)+2*n)

/-- info: true -/
#guard_msgs in
#eval (List.range 17).all fun a => (List.range 17).all fun b =>
  (List.range 19).all fun i =>
    let t := ActionBits.pack [a,b]
    ActionBits.inspect i 0 t == (a == i,min a i+1) &&
    ActionBits.inspect i 1 t == (b == i,a+1+min b i+1) &&
    ActionBits.inspect i 2 t == (false,t.length)

end ATL.Checks.ArrivalSlices
