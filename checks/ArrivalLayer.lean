import ATL.Encoding.ArrivalLayerHalt

namespace ATL.Checks.ArrivalLayer
open Encoding Encoding.Listed Encoding.Listed.Forward

def trial (x y z : Nat) :=
  let d : Menus 3 := fun i =>
    if i = 0 then ⟨x+1,by omega⟩ else if i = 1 then ⟨y+1,by omega⟩ else ⟨z+1,by omega⟩
  let ps := (List.range (x+1)).flatMap fun a => (List.range (y+1)).flatMap fun b =>
    (List.range (z+1)).map fun c => putHeader a (putHeader b (putHeader c []))
  let s := MenuControl.input d
  let t := Layer.time d
  let prior := Local.run Layer.prog (t-1) (Layer.boot s)
  !Layer.prog.final prior.pc && Local.step Layer.prog prior == Layer.done ps &&
    Layer.compute s.length s == Layer.stream ps && ps == ActionBits.store d

/-- info: true -/
#guard_msgs in
#eval (List.range 4).all fun x => (List.range 4).all fun y => (List.range 4).all (trial x y)

def extreme (k : Nat) (last : Bool) : Menus (k+2) :=
  fun i => if i.val = (if last then k+1 else 0) then ⟨k+2,by omega⟩ else ⟨1,by decide⟩

def reorder (k : Nat) :=
  let d := extreme k false
  let e := extreme k true
  let xs := (Generate.produce d).words
  let ys := (Generate.produce e).words
  xs.length == ys.length && (Layer.stream xs).length == (Layer.stream ys).length &&
    Layer.time d < Layer.time e &&
    Local.run Layer.prog (Layer.time d) (Layer.boot (MenuControl.input d)) == Layer.done xs &&
    Local.run Layer.prog (Layer.time e) (Layer.boot (MenuControl.input e)) == Layer.done ys

/-- info: true -/
#guard_msgs in
#eval (List.range 10).all reorder

/-- info: true -/
#guard_msgs in
#eval Local.run Layer.prog 2 (Layer.boot []) == Layer.done [[]]

end ATL.Checks.ArrivalLayer
