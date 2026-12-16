import ATL.Complexity.TreeCompile

/-! Pending subtree handles, excluding the current decoded operation.
Each opening consumes one occurrence and adds at most one handle. -/
namespace ATL.Complexity.TreeFrontier
open Encoding TreeBuilder TreeStream WordPath
variable {k p : Nat}

def pending : State k p → List (InputFormula k p)
  | .next _ fs | .store _ _ fs _ | .copy _ fs _ => fs
  | .done _ => []

def weight (fs : List (InputFormula k p)) := fs.length + (expand fs).length

theorem opening (f : InputFormula k p) (fs : List (InputFormula k p)) :
    weight (rest f fs) ≤ weight (f :: fs) := by
  have h : (rest f fs).length ≤ fs.length+2 := by cases f <;> simp [rest]
  rw [weight,weight,expose,List.length_cons,List.length_cons]
  omega

theorem step (s : State k p) : weight (pending (tick s)) ≤ weight (pending s) := by
  cases s with
  | next b fs =>
    cases fs with
    | nil => exact Nat.le_refl _
    | cons f fs => exact opening f fs
  | store b o fs v =>
    simp only [tick]
    cases (PrefixStore.cpu b o).halt v <;> cases PrefixImage.mask o <;> exact Nat.le_refl _
  | copy b fs v =>
    simp only [tick]
    cases (MaskWords.cpu k).halt v <;> exact Nat.le_refl _
  | done b => exact Nat.le_refl _

theorem many (s : State k p) (n : Nat) :
    weight (pending (iterate tick n s)) ≤ weight (pending s) := by
  induction n generalizing s with
  | zero => exact Nat.le_refl _
  | succ n ih => exact Nat.le_trans (ih (tick s)) (step s)

theorem bound (old : PrefixImage.Image) (f : InputFormula k p) (n : Nat) :
    (pending (iterate tick n (TreeCompile.initial old f))).length ≤
      (f.decode.nodeCount+1)/2 := by
  have h := many (TreeCompile.initial old f) n
  have l := depth (pending (iterate tick n (TreeCompile.initial old f)))
  unfold weight at h
  simp only [TreeCompile.initial,pending,single,Instructions.code_length,List.length_cons,
    List.length_nil] at h l ⊢
  omega

end ATL.Complexity.TreeFrontier
