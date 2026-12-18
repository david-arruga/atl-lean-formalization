import ATL.Complexity.FreshMask

/-! A single finite control dispatches all six constructors. -/
namespace ATL.Complexity.FreshToken
open Encoding Block Instructions DecisionSeq BitDispatch FreshBranch FreshCode
variable (k : Nat) (p : Positive)

abbrev machine :=
  branch (branch (branch AtomReader.machine (stop 8 true))
    (branch (stop 8 true) FreshMask.machine))
    (branch (branch FreshMask.machine FreshMask.machine)
      (branch (stop 8 false) (stop 8 false)))

def parse : Parser k p.val :=
  fork (fork (fork (FreshAtom.atom k p.val) (fun w => some (.neg,w)))
    (fork (fun w => some (.disj,w)) (FreshMask.parse k p .next)))
    (fork (fork (FreshMask.parse k p .always) (FreshMask.parse k p .until))
      (fork (fun _ => none) (fun _ => none)))

theorem agrees : parse k p = read k p.val := by
  funext w
  cases w with
  | nil => rfl
  | cons a w =>
    cases w with
    | nil => cases a <;> rfl
    | cons b w =>
      cases w with
      | nil => cases a <;> cases b <;> rfl
      | cons c w => cases a <;> cases b <;> cases c <;> rfl

theorem spec : Spec k p machine [] (read k p.val) 3 := by
  rw [← agrees]
  unfold machine parse
  apply choice
  · apply choice
    · apply choice
      · exact FreshAtom.index_ok k p
      · exact FreshAtom.plain k p .neg _ (by intro; rfl) (by intro; rfl)
    · apply choice
      · exact FreshAtom.plain k p .disj _ (by intro; rfl) (by intro; rfl)
      · exact FreshMask.mask k p .next _ (by intros; rfl) (by simp [wide,put,cells])
  · apply choice
    · apply choice
      · exact FreshMask.mask k p .always _ (by intros; rfl) (by simp [wide,put,cells])
      · exact FreshMask.mask k p .until _ (by intros; rfl) (by simp [wide,put,cells])
    · apply choice <;> exact FreshAtom.reject k p _

end ATL.Complexity.FreshToken
