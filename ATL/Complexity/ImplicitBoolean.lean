import ATL.Complexity.ImplicitBounded
import ATL.Encoding.RelationExpr

/-! A two-block Boolean formula in negation normal form. Each
literal tests equality to its sign. The same mask partitions all
occurrences of a variable, even across different polarities. -/
namespace ATL.Complexity.Implicit.Boolean
open Encoding Guarded Listed.Relation.VM
variable {k : Nat}

abbrev Formula (k : Nat) := Expr (Fin k × Bool)
abbrev Assignment (k : Nat) := Fin k → Bool

def satisfy (f : Formula k) (v : Assignment k) :=
  f.eval (fun l => v l.1 == l.2)

def truth (c : Assignment k) (f : Formula k) :=
  ∃ x : Assignment k, ∀ y : Assignment k,
    satisfy f (fun i => if c i then x i else y i) = true

def guard : Formula k → Guard k
  | .lit true => .top
  | .lit false => .neg .top
  | .read l => .atom l.1 l.2.toNat
  | .gate true f g => .conj (guard f) (guard g)
  | .gate false f g => .disj (guard f) (guard g)

theorem linear (f : Formula k) : (guard f).size ≤ 2*f.nodes := by
  induction f with
  | lit b => cases b <;> simp [guard,Guard.size,Expr.nodes]
  | read l => simp [guard,Guard.size,Expr.nodes]
  | gate b f g ih jh => cases b <;> simp only [guard,Guard.size,Expr.nodes] <;> omega

theorem realizes (f : Formula k) (v : Assignment k) :
    (guard f).eval (fun i => (v i).toNat) = satisfy f v := by
  unfold satisfy
  induction f with
  | lit b => cases b <;> rfl
  | read l =>
    simp only [guard,Guard.eval,Expr.eval]
    cases v l.1 <;> cases l.2 <;> rfl
  | gate b f g ih jh => cases b <;> simp [guard,Guard.eval,Expr.eval,combine,ih,jh]

def binary (k : Nat) : Menus k := fun _ => ⟨2,by decide⟩
def set (v : Assignment k) : Joint (binary k) := fun i =>
  ⟨(v i).toNat,by change (v i).toNat < 2; cases v i <;> decide⟩

def get (j : Joint (binary k)) : Assignment k := fun i => (j i).val == 1

theorem onto (j : Joint (binary k)) : set (get j) = j := by
  funext i
  apply Fin.ext
  have b : (j i).val < 2 := (j i).isLt
  simp only [set,get]
  by_cases a : (j i).val = 1
  · simp [a]
  · simp [show (j i).val = 0 by omega]

theorem merge_eq (c x y : Assignment k) :
    merge c (set x) (set y) = set (fun i => if c i then x i else y i) := by
  funext i
  cases h : c i <;> simp [merge,set,h]

end ATL.Complexity.Implicit.Boolean
