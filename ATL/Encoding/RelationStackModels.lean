import ATL.Encoding.RelationStackModelRoute

/-! Validate both parsed boards. A rejected left board skips the
second call. A rejected right board skips the comparison suffix. -/
namespace ATL.Encoding.Listed.Relation.StackSweep
open ATL.Complexity VM Forward RelationCheck Validation Wire.Pull.Project

variable {R : Type} (next : R) (z : Instance)

def checkModels :=
  let B := routeModel next toUnpack
  splice (routeModel B.start secondModel) B

def checkModelsCode : FiniteCode (stageType (checkModels ())) :=
  let c := modelCode.sum Numbering.unit
  ⟨_,c.sum c⟩

def leftSource := Relation.source (lhs z)
def rightSource := Relation.source (rhs z)

def modelData := modelInput (Model.source (leftSource z))
  (Model.source (rightSource z)) z.mask.toList.reverse
def modelSteps := modelTicks (leftSource z) + modelTicks (rightSource z)

theorem models_valid (ok : legal z) :
    Transfer (checkModels next) (checkModels next).start (modelData z)
      (modelSteps z) next (unpackData z) := by
  let B := routeModel next toUnpack
  have a := route_valid B.start secondModel (leftSource z)
    (Model.source (rightSource z)) z.mask.toList.reverse ok.1
  have b := route_valid next toUnpack (Relation.source (rhs z))
    (Model.result (Relation.source (lhs z))).reverse z.mask.toList.reverse ok.2
  rw [next_model] at a
  rw [to_unpack] at b
  exact splice_run _ _ a b

theorem models_invalid (bad : ¬legal z) :
    ∃ t ≤ modelSteps z, Reject (checkModels next) (checkModels next).start (modelData z) t := by
  let B := routeModel next toUnpack
  unfold modelSteps modelTicks
  by_cases h : (leftSource z).Valid
  · have j : ¬(rightSource z).Valid := fun g => bad ⟨h,g⟩
    have a := route_valid B.start secondModel (leftSource z)
      (Model.source (rightSource z)) z.mask.toList.reverse h
    rw [next_model] at a
    obtain ⟨t,le,g⟩ := route_invalid next toUnpack (rightSource z)
      (Model.result (leftSource z)).reverse z.mask.toList.reverse j
    exact ⟨_,Nat.add_le_add (Nat.le_refl _) (by omega),after_reject _ _ a g⟩
  · obtain ⟨t,le,g⟩ := route_invalid B.start secondModel (leftSource z)
      (Model.source (rightSource z)) z.mask.toList.reverse h
    exact ⟨t,by omega,splice_reject B g⟩

def modelBudget (K n : Nat) := work K n + 4

theorem models_bound (K : Nat) (cap : z.left.players.val ≤ K) :
    modelSteps z ≤ modelBudget K (pair.bits z).length := by
  obtain ⟨a,b⟩ := costs z K cap
  unfold modelSteps modelBudget modelTicks leftSource rightSource
  omega

end ATL.Encoding.Listed.Relation.StackSweep
