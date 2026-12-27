import ATL.Complexity.ImplicitSigns

/-! Compile a first-match list directly into one Boolean formula.
For a good destination use positive guard OR tail. For a bad
destination use negative guard AND tail. First match wins even
when several tests are simultaneously true. -/
namespace ATL.Complexity.Implicit.Bank
open Encoding Guarded Boolean Listed.Relation.VM
variable {k p q : Nat} (d : Menus k) (u : Fin q → Bool) (t : Fin q)

def ordered : Rules k q → Boolean.Formula (count d)
  | [] => .lit (u t)
  | (g,j)::xs => .gate (!(u j)) (signed d (u j) g) (ordered xs)

theorem ordered_eval (l : Rules k q) (x : Assignment (count d)) :
    satisfy (ordered d u t l) x = u (choose (values (joint d x)) t l) := by
  induction l with
  | nil => rfl
  | cons a xs ih =>
    obtain ⟨g,j⟩ := a
    rw [ordered,choose]
    change combine _ (satisfy (signed d (u j) g) x) (satisfy (ordered d u t xs) x) = _
    rw [signed_eval,ih]
    cases h : g.eval (values (joint d x)) <;> cases b : u j <;> simp [combine,b]

theorem ordered_size (l : Rules k q) :
    (ordered d u t l).nodes ≤ (2*Listed.choices d+1)*weight l+1 := by
  induction l with
  | nil => simp [ordered,Expr.nodes,weight]
  | cons a xs ih =>
    obtain ⟨g,j⟩ := a
    rw [ordered,Expr.nodes,weight,Nat.mul_add,Nat.mul_add,Nat.mul_one]
    have := signed_size d (u j) g
    omega

variable (r : Guarded.Row k p q) (c : Assignment k)

def formula := ordered r.menus u r.program.fallback r.program.rules

theorem matrix (x y : Assignment (count r.menus)) :
    satisfy (formula u r) (fun i => if mask r.menus c i then x i else y i) =
      u (r.program.run (merge c (joint r.menus x) (joint r.menus y))) := by
  rw [formula,ordered_eval,mixed]
  rfl

theorem transfer : truth (mask r.menus c) (formula u r) ↔ wins r c u := by
  constructor
  · rintro ⟨x,h⟩
    refine ⟨joint _ x,fun j => ?_⟩
    have e := h (assign _ j)
    rw [matrix,onto] at e
    exact e
  · rintro ⟨j,h⟩
    refine ⟨assign _ j,fun y => ?_⟩
    rw [matrix,onto]
    exact h _

theorem square {n : Nat} (h : ToExplicit.mass r ≤ n) :
    count r.menus ≤ (n+1)^2 ∧ (formula u r).nodes ≤ 2*(n+1)^2 := by
  have b := ordered_size r.menus u r.program.fallback r.program.rules
  unfold ToExplicit.mass Program.size at h
  rw [formula,Nat.pow_two]
  constructor
  · unfold count
    exact Nat.mul_le_mul (by omega) (by omega)
  have z := Nat.mul_le_mul (show 2*Listed.choices r.menus+1 ≤ 2*(n+1) by omega)
    (show weight r.program.rules ≤ n by omega)
  rw [Nat.mul_assoc 2] at z
  rw [Nat.mul_add (n+1) n 1,Nat.mul_one]
  omega

end ATL.Complexity.Implicit.Bank
