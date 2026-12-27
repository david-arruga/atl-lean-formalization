import ATL.Complexity.SparseEndpoint

/-! Inspect the nonempty coalition annotations in prefix order.
The block clock uses the empty coalition. Each nonempty X mask
is repeated for a whole block. G and U retain one copy. -/
namespace ATL.Complexity.Sparse.Masks
open Encoding SingleArena Block Block.Paper
variable {k p : Nat} {B E : Type}

abbrev Group (k : Nat) := Fin k → Prop

open Classical in
noncomputable def entry (C : Group k) (n : Nat) : List (Group k) :=
  if C = empty then [] else List.replicate n C

theorem none (d : Nat) : entry (empty : Group k) d = [] := by simp [entry]

theorem more (C : Group k) (d : Nat) : entry C (d+1) = entry C 1 ++ entry C d := by
  by_cases h : C = empty
  · simp [h,none]
  · simp [entry,h,List.replicate_succ]

noncomputable def core (d : Nat) : Formula (Fin k) B → List (Group k)
  | .atom _ => []
  | .neg f => core d f
  | .disj f g => core d f ++ core d g
  | .next C f => entry C d ++ core d f
  | .always C f => entry C 1 ++ core d f
  | .until C f g => entry C 1 ++ core d f ++ core d g

noncomputable def trace (d : Nat) : Expr (Fin k) B → List (Group k)
  | .atom _ | .bot => []
  | .imp f g => trace d f ++ trace d g
  | .next C f => entry C d ++ trace d f
  | .always C f => entry C 1 ++ trace d f
  | .until C f g => entry C 1 ++ trace d f ++ trace d g

theorem stretch (C : Group k) (f : Block.One (Fin k)) (d : Nat) :
    core 1 (xs C f d) = entry C d ++ core 1 f := by
  induction d with
  | zero => simp [xs,entry]
  | succ d ih => rw [xs,core,ih,more C d,List.append_assoc]

theorem silent (d : Nat) : core 1 (schedule (A:=Fin k) d) = [] := by
  induction d <;> simp [schedule,Formula.conj,core,mark,bit,none, *]

theorem blocks (f : Formula (Fin k) (Fin p)) :
    core 1 (Block.translate f) = core (width p) f := by
  have aux : core 1 (code f) = core (width p) f := by
    induction f <;>
      simp [code,Formula.conj,Formula.imp,core,stretch,mark,bit,none, *]
  simp [Block.translate,frame,law,Formula.conj,Formula.imp,core,silent,mark,bit,none,aux]

theorem raised (f : Formula (Fin k) B) (d : Nat) : trace d (raise f) = core d f := by
  induction f <;> simp [raise,trace,core, *]

theorem expanded (f : Expr (Fin k) (Fin p)) (d : Nat) :
    core d (Paper.expand (wire f)).decode = trace d f := by
  induction f <;> simp [Paper.expand,wire,leaf,InputFormula.decode,trace,core,members, *]

theorem renamed (r : B → E) (f : Expr (Fin k) B) (d : Nat) :
    trace d (rename r f) = trace d f := by
  induction f <;> simp [rename,trace, *]

theorem literal (f : Expr (Fin k) (Fin p)) :
    trace 1 (SingleLiteral.image f) = trace (width (p+1)) f := by
  rw [SingleLiteral.image,raised,BlockWriter.Primitive.tree,Block.Input.exactTree,blocks,expanded]

theorem exact (f : Expr (Fin k) Nat) :
    trace 1 (target f) = trace (width (nodes f+4)) f := by
  rw [target,firstName,renamed,image,literal]
  simp only [compact,renamed,table,List.length_append,List.length_cons,List.length_nil,nodes_eq,
    rename_nodes,Nat.add_assoc]

end ATL.Complexity.Sparse.Masks
