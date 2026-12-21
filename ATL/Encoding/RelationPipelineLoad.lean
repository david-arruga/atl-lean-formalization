import ATL.Encoding.RelationPipelineLinks

namespace ATL.Encoding.Listed.Relation.VM.Pipeline
open Forward Physical

variable (K : Nat) (back : Bool) (z : Instance)

def loadTime := 2*((VM.code z back).length+1)+1+2*steps z back

theorem execute :
    (machine K back).First (.install (turn (place (VM.code z back).reverse)))
      (loadTime back z) (finish z) := by
  have g := VM.physical (Initial.left z) (Initial.right z) back z.left.start z.point
  have h := Driver.localFirst VM.prog ⟨g.1,g.2.1⟩
  have a := Initial.transport h (machine K back) State.execute (fun _ _ => rfl) (fun _ => rfl)
  exact (Copies.halves (VM.code z back)).thenRun (machine K back) State.install installLink
    (fun _ => rfl) a

end ATL.Encoding.Listed.Relation.VM.Pipeline
