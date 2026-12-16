import ATL.Complexity.FetchDense

/-! A frontier of subtree handles. Opening a node exposes a single
instruction and pushes at most two children, left before right.
Flattening the frontier is used only in the refinement proof. -/
namespace ATL.Complexity.TreeStream
open Encoding
open Instructions (Op)
variable {k p : Nat}
local notation "F" => InputFormula k p

def op : F → Op k p
  | .atom a => .atom a
  | .neg _ => .neg
  | .disj .. => .disj
  | .next c _ => .next c
  | .always c _ => .always c
  | .until c .. => .until c

def rest : F → List F → List F
  | .atom _, fs => fs
  | .neg f, fs | .next _ f, fs | .always _ f, fs => f :: fs
  | .disj f g, fs | .until _ f g, fs => f :: g :: fs

def expand (fs : List F) := fs.flatMap Instructions.code

theorem expose (f : F) (fs : List F) :
    expand (f :: fs) = op f :: expand (rest f fs) := by
  cases f <;> simp [expand,op,rest,Instructions.code]

theorem depth (fs : List F) : fs.length ≤ (expand fs).length := by
  induction fs with
  | nil => simp
  | cons f fs ih =>
    have h : 0 < f.decode.nodeCount := by cases f.decode <;> simp [Formula.nodeCount]
    simp only [expand,List.flatMap_cons,List.length_append,Instructions.code_length,
      List.length_cons] at *
    omega

theorem single (f : F) : expand [f] = Instructions.code f := by simp [expand]

theorem nextDepth (f : F) (fs : List F) :
    (rest f fs).length ≤ (expand (f :: fs)).length-1 := by
  rw [expose,List.length_cons,Nat.add_sub_cancel]
  exact depth _

end ATL.Complexity.TreeStream
