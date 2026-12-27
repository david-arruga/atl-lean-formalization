import ATL.Complexity.ATSReplaySetupTransfer

namespace ATL.Complexity.ATSOracleTape.SetupTests
open Encoding ATSStack Setup

private def four (s k j : Nat) (w : Word) (t : Nat := 512) :
    Option (Word × Word × Word × Word) :=
  let P := program s k j
  let r := P.run w t
  if P.answer r.control == some true then
    some (r.stacks (port .word),r.stacks (port .rounds),
      r.stacks (port .witness),r.stacks (port .horizon))
  else none

private def units (n : Nat) := List.replicate n true
private def w := [true,false,true,false]

#guard four 0 0 0 [] 0 == none
#guard four 0 0 0 [] 1 == some ([],units 1,units 1,units 1)
#guard four 0 1 0 [] 1 == none
#guard four 2 0 3 [] == some ([],units 4,units 1,units 8)
#guard four 1 2 0 [false] == some ([false],units 3,units 9,units 1)
#guard four 0 0 0 w 1 == some (w,units 1,units 1,units 1)
#guard four 2 1 2 w == some (w,units 36,units 6,units 36)
#guard four 1 0 3 w 2048 == some (w,units 6,units 1,units 216)

-- Two mirrors of the same stack, with the larger alphabet Option Bool.
private def idle : Program Unit Bool (Option Bool) :=
  ⟨(),fun _ => some true,fun _ _ => ((),fun _ => .stay),fun _ => none⟩
private def bit (b : Option Bool) := b.getD false
private def copy (a : Axis) (_ : Bool) := some a
private def projected (a : Axis) (b : Bool) :=
  let r := (feed idle some bit (copy a) 1 2 0).run w 512
  Program.project (.inr b) bit r

#guard projected .word true == w
#guard projected .word false == w
#guard projected .rounds true == units 6
#guard projected .witness false == units 36
#guard projected .horizon true == units 1

example (e : Nat) : HardWriter.Timed (fun u => units ((u.length+2)^e)) := unary e

example (s k j : Nat) (a : Axis) :
    Suffix s k j (fun u p z H => values u p z H a) := by
  refine ⟨_,_,_,inferInstance,inferInstance,inferInstance,idle,some,bit,copy a,
    false,bit,0,fun _ => rfl,?_⟩
  intro u
  refine ⟨_,true,(Program.Path.refl _).mono (Nat.zero_le _),rfl,?_⟩
  change ((values u _ _ _ a).map some).map bit = _
  rw [List.map_map]
  exact List.map_id _

example {n a : Nat} (T : Machine n a) (k d : Nat)
    (h : Suffix 0 k (ATSVerifier.Family.exponent k d) (bounded T)) :
    HardWriter.Timed (fun u =>
      (ATSVerifier.Family.Bounded.write T k (ATSVerifier.Family.exponent k d) u).out) := by
  rw [← funext (bounded_bytes T k (ATSVerifier.Family.exponent k d))]
  exact h.timed

end ATL.Complexity.ATSOracleTape.SetupTests
