import checks.RelationPrepare
import ATL.Encoding.RelationInitialSpec

namespace ATL.Checks.RelationInitial
open Encoding Encoding.Listed Forward Relation VM Validation RelationCheck
open RelationReader (one three sample)
open RelationPhysical (matchesTape)
open RelationValidation (examplePair)

def table (q p a : Nat) : Table q p :=
  ⟨Vector.ofFn (fun i => Vector.ofFn fun j => (a+i.val).testBit j.val),Vector.replicate q []⟩

def check (q r p : Nat) :=
  let X := table q p 2
  let Y := table r p 3
  let o := [false,true,true,false,true]
  let t := Seed.time q r p
  let x := Seed.launch q r p (Seed.dense X) (Seed.dense Y) o
  let y := Seed.result X Y o
  Local.execute Seed.prog t x == y && (startBits X Y).length == q*r*(28*p+7)+4 &&
    y.data.left == Seed.dense X && y.data.right == Seed.dense Y &&
    y.data.menu == putHeader p [] && y.data.out == (startBits X Y).reverse ++ o

/-- info: true -/
#guard_msgs in
#eval (List.range 5).all fun q => (List.range 5).all fun r => (List.range 4).all (check q r)

def drive {K : Nat} : Nat → Initial.State K → Option (Initial.State K)
  | 0,_ => none
  | t+1,x => if Initial.stopped x then some x else drive t (Initial.tick x)

def sideOK (x : Source) (s : Initial.Side) :=
  let g := Consumer.image x
  matchesTape (Streams.menus g) s.menus && matchesTape (Streams.destinations g) s.dest &&
    matchesTape (putIndex g.start []) s.point

def trial (K : Nat) (w : Word) :=
  match drive (min 200000 (Initial.budget K w.length)+1) (Initial.start K w),permitted K w with
  | some .reject,none => true
  | some (.write l r m s),some z =>
    let u := Initial.bits z
    sideOK (source (lhs z)) l && sideOK (source (rhs z)) r && matchesTape z.mask.toList.reverse m &&
      matchesTape u.reverse s.tapes.out && matchesTape (Seed.dense (Initial.left z)) s.tapes.left &&
      matchesTape (Seed.dense (Initial.right z)) s.tapes.right &&
      [false,true].all fun b => (code z b).take u.length == u
  | _,_ => false

def two : Block.Positive := ⟨2,by decide⟩

def asymmetric : Instance :=
  let x : Fin 3 → Row 1 2 3 := fun i =>
    ⟨#v[i != 0,i == 1],fun _ => if i == 1 then [[0],[1]] else [[i]],by intros; split <;> simp⟩
  let y : Fin 2 → Row 1 2 2 := fun i =>
    ⟨#v[i == 0,true],fun _ => [[i]],by simp⟩
  ⟨⟨one,two,three,⟨2,by decide⟩,x⟩,#v[true],two,⟨1,by decide⟩,y⟩

/-- info: true -/
#guard_msgs in
#eval [sample one three one false,sample one one three false,sample three one one false,
       examplePair [2] [2],examplePair [2] [],sample one one one true,asymmetric].all fun z =>
  let w := pair.bits z
  let k := z.left.players.val
  trial k w && trial (k-1) w && trial k (w++[false]) && trial k (w.take (w.length-1))

end ATL.Checks.RelationInitial
