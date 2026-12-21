import checks.RelationInitial
import ATL.Encoding.RelationPipelineVerdict

namespace ATL.Checks.RelationPipeline
open Encoding Encoding.Listed Forward Relation VM
open RelationReader (one three sample)
open RelationInitial (two)

/-- The right start can stay put or go to a differently labelled state. -/
def fork (member : Bool) : Instance :=
  let x : Fin 1 → Row 1 1 1 := fun _ => ⟨#v[false],fun _ => [[0]],by simp⟩
  let y : Fin 2 → Row 1 1 2 := fun i => ⟨#v[i == 0],fun _ => [[1],[0]],by simp⟩
  ⟨⟨one,one,one,⟨0,by decide⟩,x⟩,#v[member],two,⟨1,by decide⟩,y⟩

def drive {K : Nat} {b : Bool} : Nat → Pipeline.State K b → Option (Option Bool)
  | 0,_ => none
  | t+1,s => if Pipeline.stopped s then some (Pipeline.result s) else drive t (Pipeline.tick s)

def trial (K : Nat) (w : Word) (b : Bool) (expected : Option Bool) :=
  (limited K w b).1 == expected &&
    drive (min 250000 (Pipeline.budget K w.length)+1) (Pipeline.start K b w) == some expected

/-- info: true -/
#guard_msgs in
#eval let w := pair.bits (fork true)
      trial 1 w false (some true) && trial 1 w true (some false) &&
      trial 1 (pair.bits (fork false)) false (some false) &&
      trial 0 w false none && trial 1 (w++[false]) true none &&
      trial 1 (w.take (w.length-1)) false none

/-- info: true -/
#guard_msgs in
#eval trial 1 [] false none && trial 1 (pair.bits (sample one one one true)) false none &&
  trial 1 (pair.bits (RelationValidation.examplePair [2] [1,2])) true none &&
  trial 1 (pair.bits (sample one one one false)) true (some false)

end ATL.Checks.RelationPipeline
