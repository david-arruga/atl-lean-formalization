import ATL.Encoding.RelationStackUnpack

/-! The exact successful output of validation is sufficient input
to a polynomial comparison suffix. Both game readers are charged. -/
namespace ATL.Encoding.Listed.Relation.StackSweep
open ATL.Complexity VM Forward RelationCheck Validation

variable (z : Instance) (K : Nat) (back : Bool)

def unpackBudget (K n : Nat) := 2*Unpack.budget (work K n)+6

theorem unpack_bound (cap : z.left.players.val ≤ K) (ok : legal z) :
    unpackSteps z ≤ unpackBudget K (pair.bits z).length := by
  obtain ⟨a,b⟩ := costs z K cap
  have x := (Unpack.onTape _ ok.1 _ a).1
  have y := (Unpack.onTape _ ok.2 _ b).1
  unfold unpackSteps unpackBudget leftBare rightBare
  omega

theorem unpack_poly : Pipeline.Polynomial (unpackBudget K) := by
  unfold unpackBudget
  simp only [Unpack.budget,Streams.budget,work]
  repeat' first | exact .input | apply Pipeline.Polynomial.const | apply Pipeline.Polynomial.add |
    apply Pipeline.Polynomial.mul | apply Pipeline.Polynomial.power

def validatedSuffix : Suffix PairLane K back :=
  let T := seedSuffix K back
  prepend T (unpackStage T.device.start) unpackStageCode unpackData (unpackBudget K)
    (unpack_poly K) (fun w cap ok => ⟨_,unpack_bound w K cap ok,unpack_run w _⟩)

def validatedSteps := unpackSteps z+
  (seedSteps z+(binarySteps z+(groupingSteps z+indexSteps z back)))

theorem validated_first :
    let T := validatedSuffix K back
    First T.device T.device.start (unpackData z) (validatedSteps z back) (VM.decision z back) :=
  transfer _ _ (unpack_run z _) (seed_first z K back)

def physicalValidation (s : Data PairLane) : Validation.State K :=
  .pass (Physical.place (s (.inl (.inl (.inl 0))))) (Physical.place (s (.inr (.inl 0))))
    (Physical.place (s (.inl (.inl (.inr 0)))))

theorem validation_success : physicalValidation K (unpackData z) = success z := rfl

end ATL.Encoding.Listed.Relation.StackSweep
