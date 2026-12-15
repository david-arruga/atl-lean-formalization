import ATL.Complexity.TokenLeaf

/-! A fixed three-bit dispatch. The two unused codes reject.
Strong until and disjunction each contribute two children. -/
namespace ATL.Complexity.TokenMachine
open Encoding Block Skip DecisionSeq TokenCall TokenLeaf BitDispatch TokenBranch

abbrev machine :=
  branch (branch (branch (action AtomReader.machine 0) (action (stop 8 true) 1))
    (branch (action (stop 8 true) 2) (action maskTM 1)))
    (branch (branch (action maskTM 1) (action maskTM 2))
      (branch (stop 9 false) (stop 9 false)))

def parse (k p : Nat) :=
  fork (fork (fork (body (dropValue (index p)) 0) (body some 1))
    (fork (body some 2) (body (RowScan.mask k) 1)))
    (fork (fork (body (RowScan.mask k) 1) (body (RowScan.mask k) 2))
      (fork (fun _ => none) (fun _ => none)))

theorem agrees (k p : Nat) : parse k p = TreeScan.token k p := by
  funext w
  cases w with
  | nil => rfl
  | cons a w =>
    cases w with
    | nil => cases a <;> rfl
    | cons b w =>
      cases w with
      | nil => cases a <;> cases b <;> rfl
      | cons c w =>
        cases a <;> cases b <;> cases c <;>
          simp [parse,fork,body,dropValue,index,TreeScan.token,Function.comp_def]

def ticks (n : Nat) := 1+(1+(1+cost n))

theorem spec (k p : Positive) :
    Spec k p machine [] (TreeScan.token k.val p.val) ticks := by
  rw [← agrees]
  unfold machine parse ticks
  apply choice
  · apply choice
    · apply choice
      · exact atom k p
      · exact bool k p _ 1 (by decide)
    · apply choice
      · exact bool k p _ 2 (by decide)
      · exact mask k p _ 1 (by decide)
  · apply choice
    · apply choice
      · exact mask k p _ 1 (by decide)
      · exact mask k p _ 2 (by decide)
    · apply choice <;> exact TokenBranch.reject k p _ _

end ATL.Complexity.TokenMachine
