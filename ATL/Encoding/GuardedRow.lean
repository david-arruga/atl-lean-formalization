import ATL.Encoding.ListedCompiler

/-! LMO08 Definition 2.2. A guard may mention a value outside the local
menu. Such a test is false on legal profiles. A final unconditional
destination is part of every program, including a program with no tests. -/
namespace ATL.Encoding.Guarded
variable {k p q : Nat}

inductive Guard (k : Nat) where
  | top
  | atom (agent : Fin k) (value : Nat)
  | neg (g : Guard k)
  | conj (g h : Guard k)
  | disj (g h : Guard k)

namespace Guard

def eval (j : Fin k → Nat) : Guard k → Bool
  | .top => true
  | .atom a v => j a == v
  | .neg g => !eval j g
  | .conj g h => eval j g && eval j h
  | .disj g h => eval j g || eval j h

def size : Guard k → Nat
  | .top | .atom .. => 1
  | .neg g => size g + 1
  | .conj g h | .disj g h => size g + size h + 1

end Guard

abbrev Rules (k q : Nat) := List (Guard k × Fin q)

def choose (j : Fin k → Nat) (fallback : Fin q) : Rules k q → Fin q
  | [] => fallback
  | (g,t) :: rest => if g.eval j then t else choose j fallback rest

structure Program (k q : Nat) where
  rules : Rules k q
  fallback : Fin q

def values {d : Menus k} (j : Joint d) : Fin k → Nat := fun a => (j a).val

def Program.run (r : Program k q) {d : Menus k} (j : Joint d) :=
  choose (values j) r.fallback r.rules

def weight : Rules k q → Nat
  | [] => 0
  | (g,_) :: xs => g.size + 1 + weight xs

def Program.size (r : Program k q) := weight r.rules + 2

structure Row (k p q : Nat) where
  labels : Vector Bool p
  menus : Menus k
  program : Program k q

/-- Semantic interpretation. A function-valued row here is not
evidence of a materialized explicit table. -/
def Row.expand (r : Row k p q) : GameRow k p q where
  labels := r.labels
  menus := r.menus
  next := r.program.run

structure Bill (X : Type) where
  out : X
  cost : Nat

end ATL.Encoding.Guarded
