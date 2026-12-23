import ATL.Encoding.RelationStackIter
import ATL.Encoding.RelationPipelineGenerate

/-! From two prepared menu streams, reversed seed bits, a unary
round count and the two headers to the first Boolean answer. -/
namespace ATL.Encoding.Listed.Relation.StackSweep
open ATL.Complexity VM Forward RelationCheck

def queryRoute : Plan IterLane := route fun
  | .inl (.inl i) => match i.val with
    | 1 => some (.inr 1)
    | 2 => some (.inr 2)
    | _ => some (.inl (.inl i))
  | j => some j

def queryControl : Controller (ScriptPC Framed.write ⊕ LoadPC) IterLane := extendControl (extendControl pointed)

def switchQuery : Stage Unit (ScriptPC Framed.write ⊕ LoadPC) IterLane where
  start := ()
  input _ := blank
  answer _ := none
  rule _ _ := (.inr queryControl.start,queryRoute)

def prepared (back : Bool) :=
  chain (splice (iterStage back ()) switchQuery) queryControl

variable (z : Instance) (back : Bool)

def headers (n : Nat) := registers n (putHeader z.left.start.val []) (putHeader z.point.val [])

def preparedData := joinData (roundData (Initial.left z) (Initial.right z) (Initial.bits z).reverse)
  (headers z (z.left.states.val*z.states.val))

def preparedSteps :=
  iterSteps back (Initial.left z) (Initial.right z) (z.left.states.val*z.states.val)+1+
    pointSweeps z back

def remaining := five (Rows.menus (Initial.left z)) (Rows.menus (Initial.right z)) [] [] []

theorem query_eq :
    apply queryRoute (iterData back (Initial.left z) (Initial.right z)
      (putHeader z.left.start.val []) (putHeader z.point.val []) 0 (z.left.states.val*z.states.val)) =
    joinData (joinData (queryBank z back) (remaining z)) (headers z 0) := by
  funext k
  cases k with
  | inl i =>
    suffices h : (fun j => apply queryRoute (iterData back (Initial.left z) (Initial.right z)
        (putHeader z.left.start.val []) (putHeader z.point.val []) 0 (z.left.states.val*z.states.val))
        (.inl j)) = joinData (queryBank z back) (remaining z) from congrFun h i
    exact sweep_ext rfl rfl
  | inr j => rfl

theorem prepared_first :
    First (prepared back) (prepared back).start (preparedData z)
      (preparedSteps z back) (VM.decision z back) := by
  have g := iter_generated () back (Initial.left z) (Initial.right z) (z.left.start,z.point)
  have f := extended_first (extended_first (pointed_first z back) (remaining z)) (headers z 0)
  rw [← query_eq] at f
  refine transfer _ _ (splice_run _ switchQuery g ?_) f
  exact Transfer.exit (a := queryRoute) rfl rfl

theorem prepared_iff (ok : legal z) :
    ∃ b, First (prepared back) (prepared back).start (preparedData z)
      (preparedSteps z back) b ∧ (b = true ↔ Related z back ok) :=
  ⟨_,prepared_first z back,VM.semantic z back ok⟩

theorem prepared_time :
    2*preparedSteps z back =
      Pipeline.stagesTime back z+1+Pipeline.loadTime back z+
        (z.left.states.val*z.states.val*((6*z.states.val+8)*z.left.states.val+4)+7) := by
  have g := round_time back (Initial.left z) (Initial.right z)
  have f := point_clock z back
  unfold preparedSteps iterSteps Pipeline.stagesTime Stages.cost
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_add,Nat.mul_left_comm 2 (z.left.states.val*z.states.val),
    Nat.mul_add,g]
  simp only [Nat.mul_add]
  omega

end ATL.Encoding.Listed.Relation.StackSweep
