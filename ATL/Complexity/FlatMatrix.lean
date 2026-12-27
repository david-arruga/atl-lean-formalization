import ATL.Complexity.FlatExtend

/-! Propositional CNF with explicit truth and falsity over an existing atom.
The leading tautology fixes the base atom used by both empty folds. -/
namespace ATL.Complexity.FlatSAT
open Encoding ATSClauses

variable {p r t m k : Nat}

abbrev Tree (k m : Nat) := InputFormula k m

def both (f g : Tree k m) : Tree k m := .neg (.disj (.neg f) (.neg g))
def top (k : Nat) (a : Fin m) : Tree k m := .disj (.atom a) (.neg (.atom a))
def literal (k : Nat) (l : Fin m × Bool) : Tree k m :=
  if l.2 then .atom l.1 else .neg (.atom l.1)
def clause (k : Nat) (a : Fin m) (c : List (Fin m × Bool)) :=
  c.foldr (fun l g => InputFormula.disj (literal k l) g) (.neg (top k a))
def clauses (k : Nat) (a : Fin m) (f : CNF.Form m) :=
  f.foldr (fun c g => both (clause k a c) g) (top k a)
def matrix (k : Nat) (a : Fin m) (f : CNF.Form m) := both (top k a) (clauses k a f)

theorem baseAtom (a : Fin m) (f : CNF.Form m) :
    (matrix k a f).decode.baseAtom = a := rfl

theorem clauseProp (a : Fin m) (c : List (Fin m × Bool)) :
    Flat.propOnly (clause k a c).decode := by
  induction c with
  | nil => exact ⟨trivial,trivial⟩
  | cons l c h =>
    refine ⟨?_,h⟩
    unfold literal
    split <;> trivial

theorem matrixProp (a : Fin m) (f : CNF.Form m) :
    Flat.propOnly (matrix k a f).decode := by
  refine ⟨⟨trivial,trivial⟩,?_⟩
  induction f with
  | nil => exact ⟨trivial,trivial⟩
  | cons c f h => exact ⟨clauseProp a c,h⟩

theorem conjunction (v : Fin m → Prop) (f g : Tree k m) :
    Flat.eval v (both f g).decode ↔ Flat.eval v f.decode ∧ Flat.eval v g.decode := by
  simp [both,InputFormula.decode,Flat.eval]

theorem clauseEval (a : Fin m) (v : Fin m → Bool) (c : List (Fin m × Bool)) :
    Flat.eval (fun i => v i = true) (clause k a c).decode ↔ ∃ l ∈ c, v l.1 = l.2 := by
  induction c with
  | nil => simp [clause,top,Flat.eval,InputFormula.decode]
  | cons l c h =>
    change Flat.eval _ (literal k l).decode ∨ Flat.eval _ (clause k a c).decode ↔ _
    rw [h]
    cases e : l.2 <;> simp [literal,e,Flat.eval,InputFormula.decode]

theorem matrixEval (a : Fin m) (v : Fin m → Bool) (f : CNF.Form m) :
    Flat.eval (fun i => v i = true) (matrix k a f).decode ↔ CNF.Holds f v := by
  have t : Flat.eval (fun i => v i = true) (top k a).decode := Classical.em _
  rw [matrix,conjunction,and_iff_right t]
  induction f with
  | nil => exact iff_of_true t (by simp [CNF.Holds])
  | cons c f h =>
    change Flat.eval _ (both (clause k a c) (clauses k a f)).decode ↔ _
    rw [conjunction,clauseEval]
    refine (and_congr_right (fun _ => h)).trans ?_
    simp [CNF.Holds]

end ATL.Complexity.FlatSAT
