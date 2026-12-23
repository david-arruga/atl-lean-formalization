import ATL.Encoding.RelationStackIndex

namespace ATL.Checks.RelationStackMenus
open Encoding Listed.Relation Listed.Relation.StackSweep
open Listed.Forward

abbrev Snapshot := Vector Word 15 × Vector Word 5 × Vector Word 3

def snapshot (s : Data IterLane) : Snapshot :=
  (Vector.ofFn (fun i : Port => s (.inl (.inl i))),
   Vector.ofFn (fun j : Extra => s (.inl (.inr j))),
   Vector.ofFn (fun k : Fin 3 => s (.inr k)))

def readBank (v : Snapshot) : Data IterLane :=
  Sum.elim (Sum.elim (fun i => v.1[i.val]) (fun j => v.2.1[j.val])) (fun k => v.2.2[k.val])

example (s : Data IterLane) : readBank (snapshot s) = s := by
  funext k
  rcases k with (i|j)|k <;> simp [readBank,snapshot]

def checkStage {Q : Type} (a : Stage Q Unit IterLane) (s e : Data IterLane) (last : Nat) :
    Bool := Id.run do
  let mut pc := a.start
  let mut data := snapshot s
  for n in [:last] do
    if (a.answer pc).isSome then return false
    let x := readBank data
    let (p,b) := a.rule pc (column x 0)
    data := snapshot (StackSweep.apply b x)
    match p with
    | .inl q => pc := q
    | .inr _ => return n+1 == last && data == snapshot e
  return false

def trial (x y : Word) (r : Nat) : Bool :=
  let a := [true,false]
  let b := [false,true,true]
  let o := [false,false,true]
  let f := registers 3 [false] [true,true,false]
  let s := joinData (turning r o x y a b) f
  let t := joinData (layout ⟨x.reverse ++ a,[],0⟩ ⟨y.reverse ++ b,[],0⟩ r o) f
  checkStage (extendStage (menuStage ())) s t (max x.length y.length+1)

#guard trial [] [] 0
#guard trial [false] [] 1
#guard trial [] [true,false] 2
#guard trial [true,false,true,false] [false,true] 3
#guard trial [true,false] [false,true,false,true] 4
#guard trial [false,true,true] [true,true,false] 5

/-- Include the product script and both menu reversals. The two
headers and the seed have different bit patterns. -/
def countTrial (q r : Nat) (x y : Word) : Bool :=
  let u := [true,false]
  let v := [true,true,false]
  let o := [false,true,true,false]
  let a := splice (countStage ()) (extendStage (menuStage ()))
  let e := joinData (layout ⟨x,[],0⟩ ⟨y,[],0⟩ r o) (registers (q*r) u v)
  checkStage a (countBank q r x.reverse y.reverse o u v) e
    (VM.RepeatCount.ticks q r+3+(max x.length y.length+1))

#guard countTrial 0 0 [] []
#guard countTrial 3 0 [true,false] []
#guard countTrial 0 3 [] [false,true]
#guard countTrial 1 4 [false] [true,true,false]
#guard countTrial 3 2 [true,false,true] [false]

open Listed Listed.Relation

def answerAt {Q : Type} (a : Controller Q IterLane) (s : Data IterLane)
    (last : Nat) (expected : Bool) : Bool := Id.run do
  let mut pc := a.start
  let mut data := snapshot s
  for _ in [:last] do
    if (a.answer pc).isSome then return false
    let x := readBank data
    let (p,b) := a.rule pc (column x 0)
    data := snapshot (StackSweep.apply b x)
    pc := p
  return a.answer pc == some expected

/-- Unequal state counts and a nonzero right query. Simulation and
bisimulation give different answers for the selected player. -/
def fork (member : Bool) : Instance :=
  let one : Block.Positive := ⟨1,by decide⟩
  let two : Block.Positive := ⟨2,by decide⟩
  let x : Fin 1 → Row 1 1 1 := fun _ => ⟨#v[false],fun _ => [[0]],by simp⟩
  let y : Fin 2 → Row 1 1 2 := fun i => ⟨#v[i == 0],fun _ => [[1],[0]],by simp⟩
  ⟨⟨one,one,one,⟨0,by decide⟩,x⟩,#v[member],two,⟨1,by decide⟩,y⟩

def complete (member back : Bool) : Bool :=
  let z := fork member
  let expected := member && !back
  (limited 1 (pair.bits z) back).1 == some expected &&
    answerAt (fromIndex back) (indexedData z) (indexSteps z back) expected

#guard complete true false
#guard complete true true
#guard complete false false
#guard complete false true

end ATL.Checks.RelationStackMenus
