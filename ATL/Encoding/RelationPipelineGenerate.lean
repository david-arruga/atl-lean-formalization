import ATL.Encoding.RelationPipelineLoad

namespace ATL.Encoding.Listed.Relation.VM.Pipeline
open Forward Physical

variable (K : Nat) (back : Bool) (z : Instance)

def stagesTime := Stages.cost back (Initial.left z) (Initial.right z) (z.left.start,z.point)
  (z.left.states.val*z.states.val)

theorem generate :
    (machine K back).First
      (.rounds (Stages.start back (Initial.left z) (Initial.right z) (z.left.start,z.point)
        (z.left.states.val*z.states.val) (Initial.bits z).reverse))
      (stagesTime back z+1+loadTime back z) (finish z) := by
  have g := Stages.generated back (Initial.left z) (Initial.right z) (z.left.start,z.point)
  have e : Stages.stopped (Stages.finish back (z.left.start,z.point) (VM.code z back).reverse) =
      true := g.stop
  apply g.thenRun (machine K back) State.rounds roundsLink (fun _ => rfl)
  change (machine K back).First
    (tick (.rounds (Stages.finish back (z.left.start,z.point) (VM.code z back).reverse))) _ _
  unfold Stages.finish at e ⊢
  rw [tick,if_pos e]
  exact execute K back z

end ATL.Encoding.Listed.Relation.VM.Pipeline
