import ATL.Complexity.FlatPrintTree

/-! Read each signed variable from the generated tableau.
The CNF stream needs no extra input, including at the empty boundaries. -/
namespace ATL.Complexity.FlatSAT
open Encoding ATSClauses

variable {p r t m k : Nat}
open ATSRetained.Family
variable {X : Type} {C : Context X} {d q b : X → Nat}

def litPart (k : Nat) (l : Fin m × Bool) := [false,true,false] ++ tree (literal k l)

theorem clause_bits (a : Fin m) (c : List (Fin m × Bool)) :
    tree (clause k a c) = c.flatMap (litPart k) ++ tree (.neg (top k a)) := by
  induction c with
  | nil => rfl
  | cons l c ih =>
    rw [List.flatMap_cons,litPart,List.append_assoc,List.append_assoc,← ih]
    change tree (.disj (literal k l) (clause k a c)) = _
    simp only [tree,putTree,← putTree_append,List.nil_append]; rfl

theorem clauses_bits (a : Fin m) (f : CNF.Form m) :
    tree (clauses k a f) = f.flatMap (fun c => part (clause k a c)) ++ tree (top k a) := by
  induction f with
  | nil => rfl
  | cons c f ih =>
    change tree (both (clause k a c) (clauses k a f)) = _
    rw [both_bits,ih,List.flatMap_cons,List.append_assoc]

theorem emitLit (a : Num C d) {l : (x : X) → Fin (d x) × Bool}
    (h : Emit C (fun x => lit (l x))) : Emit C (fun x => litPart (q x) (l x)) := by
  have b : Bit C (fun x => (l x).2) := atom_sign h
  have s : Num C (fun x => (l x).1.val) := atom_index h
  have t := emitAtom (q:=q) (i:=fun x => (l x).1) a s
  have e (x : X) : tree (literal (q x) (l x)) = if (l x).2 then
      tree (.atom (l x).1 : Tree (q x) _) else tree (.neg (.atom (l x).1) : Tree (q x) _) := by
    unfold literal
    split <;> rfl
  simp only [litPart,e]
  exact append (fixed C _) (branch b t (neg t))

variable {i : (x : X) → Fin (d x)}

theorem emitClause (a : Num C d) (s : Num C (fun x => (i x).val))
    {c : (x : X) → List (Fin (d x) × Bool)} (h : ClauseOf C c) :
    Emit C (fun x => tree (clause (q x) (i x) (c x))) := by
  have t := h.each (f:=fun x => litPart (q x))
    (emitLit (C:=ATSRetained.Family.extend h.length) (d:=fun v => d v.1) (q:=fun v => q v.1)
      (l:=fun v => (c v.1).get v.2) (lift h.length a) h.current)
  simp only [clause_bits]
  exact append t (neg (emitTop (q:=q) a s))

theorem emitMatrix (a : Num C d) (s : Num C (fun x => (i x).val))
    {f : (x : X) → CNF.Form (d x)} (h : FormOf C f) :
    Emit C (fun x => tree (matrix (q x) (i x) (f x))) := by
  have t := h.each (f:=fun x c => part (clause (q x) (i x) c))
    (emitPart (emitClause (C:=ATSRetained.Family.extend h.length) (d:=fun v => d v.1) (q:=fun v => q v.1)
      (i:=fun v => i v.1) (c:=fun v => (f v.1).get v.2)
      (lift h.length a) (lift h.length s) h.current))
  have u := emitTop (q:=q) a s
  apply emitBoth u
  simp only [clauses_bits]
  exact append t u

end ATL.Complexity.FlatSAT
