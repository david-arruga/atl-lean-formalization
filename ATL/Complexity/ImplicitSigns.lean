import ATL.Complexity.ImplicitBank

/-! Compile both polarities without duplicating a test. When a
selected index has the required answer the disjunction can stop.
Otherwise a negative literal guards the rest of the conjunction. -/
namespace ATL.Complexity.Implicit.Bank
open Encoding Guarded Boolean Listed.Relation.VM
variable {k : Nat} (d : Menus k)

def branch {n : Nat} (a : Fin n) (b : Bool) (f : Boolean.Formula n) :=
  Expr.gate (!b) (.read (a,b)) f

theorem branch_eval {n : Nat} (a : Fin n) (b : Bool) (f : Boolean.Formula n)
    (x : Assignment n) : satisfy (branch a b f) x = if x a then b else satisfy f x := by
  cases b <;> cases h : x a <;> simp [branch,satisfy,Expr.eval,combine,h]

def test (i : Fin k) (t : Nat) (b : Bool) : Nat → Boolean.Formula (count d)
  | 0 => .lit ((0 == t) == b)
  | n+1 => branch (addr d i n) ((n == t) == b) (test i t b n)

theorem test_eval (i : Fin k) (t : Nat) (b : Bool) (x : Assignment (count d)) (n : Nat) :
    satisfy (test d i t b n) x = ((pick (fun j => x (addr d i j)) n == t) == b) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [test,branch_eval,pick,ih]
    split <;> rfl

theorem test_size (i : Fin k) (t : Nat) (b : Bool) (n : Nat) :
    (test d i t b n).nodes = 2*n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [test,branch,Expr.nodes,ih]; omega

def signed (b : Bool) : Guard k → Boolean.Formula (count d)
  | .top => .lit b
  | .atom i t => test d i t b (d i).val
  | .neg g => signed (!b) g
  | .conj g h => .gate b (signed b g) (signed b h)
  | .disj g h => .gate (!b) (signed b g) (signed b h)

theorem signed_eval (b : Bool) (g : Guard k) (x : Assignment (count d)) :
    satisfy (signed d b g) x = (g.eval (values (joint d x)) == b) := by
  have gate (a : Bool) (f g : Boolean.Formula (count d)) :
      satisfy (.gate a f g) x = combine a (satisfy f x) (satisfy g x) := rfl
  induction g generalizing b with
  | top => cases b <;> rfl
  | atom i t => exact test_eval ..
  | neg g ih =>
    rw [signed,ih,Guard.eval]
    cases g.eval (values (joint d x)) <;> cases b <;> rfl
  | conj g h ih jh | disj g h ih jh =>
    rw [signed,gate,ih,jh,Guard.eval]
    cases g.eval (values (joint d x)) <;> cases h.eval (values (joint d x)) <;> cases b <;> rfl

theorem signed_size (b : Bool) (g : Guard k) :
    (signed d b g).nodes ≤ (2*Listed.choices d+1)*g.size := by
  induction g generalizing b with
  | top => simp [signed,Expr.nodes,Guard.size]
  | atom i t => rw [signed,test_size,Guard.size]; have := local_bound d i; omega
  | neg g ih => rw [signed,Guard.size,Nat.mul_add,Nat.mul_one]; have := ih (!b); omega
  | conj g h ih jh | disj g h ih jh =>
    rw [signed,Expr.nodes,Guard.size,Nat.mul_add,Nat.mul_add,Nat.mul_one]
    have := ih b
    have := jh b
    omega

end ATL.Complexity.Implicit.Bank
