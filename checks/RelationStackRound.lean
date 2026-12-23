import ATL.Encoding.RelationStackRound

namespace ATL.Checks.RelationStackRound
open Encoding Listed.Relation Listed.Relation.StackSweep
open RelationCheck

/-- Materialize both vectors between sweeps. A function-valued
snapshot may re-evaluate the entire preceding trace on every read. -/
abbrev Snapshot := Vector Word 15 × Vector Word 5

def snapshot (s : Data SweepLane) : Snapshot :=
  (Vector.ofFn (fun i : Port => s (.inl i)),Vector.ofFn (fun j : Extra => s (.inr j)))

def readBank (v : Snapshot) : Data SweepLane :=
  Sum.elim (fun i => v.1[i.val]) (fun j => v.2[j.val])

example (s : Data SweepLane) : readBank (snapshot s) = s := by
  funext k
  cases k <;> simp [readBank,snapshot]

/-- Keep the interpreter polymorphic in the program counter. This
avoids specializing the loop to a deeply nested sum of finite types. -/
def execute {Q : Type} (a : Stage Q Unit SweepLane) (initial expected : Data SweepLane)
    (last : Nat) : Bool := Id.run do
  let mut pc := a.start
  let mut data := snapshot initial
  for n in [:last] do
    if (a.answer pc).isSome then return false
    let s := readBank data
    let (p,b) := a.rule pc (column s 0)
    data := snapshot (StackSweep.apply b s)
    match p with
    | .inl q => pc := q
    | .inr _ =>
      let s := readBank data
      let e := expected
      return n+1 == last &&
        ((List.finRange 5).all fun k => s (.inr k) == e (.inr k)) &&
        (List.finRange 15).all fun k => s (.inl k) == e (.inl k)
  return false

def trial {q r : Nat} (X : Table q 0) (Y : Table r 0) (back : Bool) : Bool :=
  let o := [false,true,false]
  execute (roundStage back ()) (roundData X Y o)
    (roundData X Y ((VM.cycleBits X Y back).reverse ++ o)) (roundSteps back X Y)

def empty : Table 0 0 := ⟨#v[],#v[]⟩
def X : Table 2 0 := ⟨#v[#v[],#v[]],#v[[],[[0],[1,0]]]⟩
def Y : Table 1 0 := ⟨#v[#v[]],#v[[[0]]]⟩

#guard trial empty empty false
#guard trial empty Y true
#guard trial X empty false
#guard trial X Y false
#guard trial Y X true
#guard trial X X true

end ATL.Checks.RelationStackRound
