import checks.RelationReader
import ATL.Encoding.RelationPhysical

namespace ATL.Checks.RelationPhysical
open Encoding Encoding.Listed Relation Reader Reader.Serial Forward.Physical
open RelationReader (one three sample)

def trace {K : Nat} : Nat → Loader.Machine K → Option (Nat × Loader.Machine K)
  | 0,_ => none
  | t+1,m =>
    if Loader.stopped m then some (0,m)
    else (trace t (Loader.tick m)).map fun v => (v.1+1,v.2)

def matchesTape (u : Word) (t : Tape) :=
  t.head == (u.length : Int) &&
    (List.range (u.length+2)).all fun i => t.cells i == (place u).cells i

def trial (K : Nat) (w : Word) :=
  match trace (2*K+55*w.length+8) (Loader.boot K w) with
  | none => false
  | some (t,m) =>
    let exactTime := (RelationReader.run (13*w.length+2) (Reader.boot K w)).map
      (fun (z : Nat × Option Logs) => Loader.setup K w.length+4*z.1)
    exactTime == some t &&
      match (Reader.wanted K w).map (fun (v : PC × Word × Logs) => v.2.2),m.body.phase with
      | none,.fetch .bad => true
      | some o,.fetch .done => matchesTape o.left m.body.tapes.left &&
          matchesTape o.mask m.body.tapes.out && matchesTape o.right m.body.tapes.right
      | _,_ => false

/-- info: true -/
#guard_msgs in
#eval [sample one three one false,sample three one three true,
       sample one ⟨9,by decide⟩ ⟨6,by decide⟩ false].all fun z =>
  let w := pair.bits z
  let k := z.left.players.val
  trial k w && trial (k-1) w && trial (k+1) w && trial k (w++[false]) &&
    trial k (w.take (w.length-1)) && trial k [] && trial k (List.replicate k true)

/-- info: true -/
#guard_msgs in
#eval let w := pair.bits (sample one three one false)
      (List.range w.length).all fun i =>
        trial 1 (w.take i) && trial 1 (w.take i ++ [!w[i]?.getD false] ++ w.drop (i+1))

end ATL.Checks.RelationPhysical
