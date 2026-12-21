import checks.RelationValidation
import ATL.Encoding.RelationVMDecision

namespace ATL.Checks.RelationVM
open Encoding Encoding.Listed Relation RelationCheck Forward
open RelationReader (one three sample)
open RelationValidation (examplePair)

def graph (extra : Bool) : Instance :=
  let two : Block.Positive := ⟨2,by decide⟩
  let row : Bool → Fin 2 → Row 1 1 2 := fun more i =>
    ⟨#v[i == 1],fun _ => if more && i == 0 then [[0],[1]] else [[i]],by intros; split <;> simp⟩
  ⟨⟨one,one,two,⟨0,by decide⟩,row extra⟩,#v[true],two,⟨0,by decide⟩,row (!extra)⟩

def trial (z : Instance) (back : Bool) (want : Option Bool) :=
  let w := pair.bits z
  let k := z.left.players.val
  VM.decideWord k w back == want && (limited k w back).1 == want &&
    VM.decideWord (k-1) w back == none && VM.decideWord k (w++[true]) back == none

/-- info: true -/
#guard_msgs in
#eval [false,true].all fun b =>
  trial (graph false) b (some (!b)) && trial (graph true) b (some false) &&
    trial (examplePair [2] [2]) b (some false) &&
    trial (examplePair [2] [1,2]) b none && trial (examplePair [] [1]) b none &&
    trial (sample one three one false) b (some false)

def table (mask : Nat) : Table 2 1 :=
  ⟨Vector.ofFn (fun i => #v[mask.testBit i.val]),
    Vector.ofFn (fun i => if mask.testBit (i.val+2) then [[0,1],[1]] else [[i]])⟩

def check (x y : Table 2 1) (b : Bool) :=
  let w := VM.program x y b 1 0
  let t := VM.time x y b 1 0
  let r := Local.execute VM.prog t (VM.ready w [] [] [])
  w.length ≤ t && t ≤ 2*w.length && r.pc == .done &&
    r.data.bits == [answer x y b 1 0] && r.data.left == VM.memory (compute x y b 4) &&
    r.data.right.isEmpty && r.data.menu.isEmpty && r.data.out.isEmpty

/-- info: true -/
#guard_msgs in
#eval (List.range 16).all fun i => (List.range 16).all fun j =>
  [false,true].all (check (table i) (table j))

def tiny (b : Bool) : Table 1 1 := ⟨#v[#v[b]],#v[[[0]]]⟩

def physical (a b back : Bool) :=
  let w := VM.program (tiny a) (tiny b) back 0 0
  let t := 2*VM.time (tiny a) (tiny b) back 0 0
  let s := VM.installed w
  let before := Local.after VM.prog (t-1) s
  let last := Local.pulse VM.prog before
  !Local.stopped VM.prog before.phase && Local.stopped VM.prog last.phase &&
    Physical.scan last.tapes.bits == some (a == b)

/-- info: true -/
#guard_msgs in
#eval [false,true].all fun a => [false,true].all fun b => [false,true].all (physical a b)

end ATL.Checks.RelationVM
