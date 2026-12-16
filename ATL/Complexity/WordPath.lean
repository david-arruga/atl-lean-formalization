import ATL.Complexity.IndexBuild

/-! A deterministic trace of indexed instructions. Each transition
checks its operands against one inclusive word bound. Halts have no
live successor. A path therefore counts exactly the ticks to its end. -/
namespace ATL.Complexity.WordPath
variable {α : Type}

structure Machine (α : Type) where
  tick : α → α
  legal : Nat → α → Prop
  halt : α → Bool

inductive Path (M : Machine α) (B : Nat) : α → Nat → α → Prop
  | refl (s : α) : Path M B s 0 s
  | step {s t : α} {n : Nat} (live : M.halt s = false) (ok : M.legal B s)
      (rest : Path M B (M.tick s) n t) : Path M B s (n+1) t

variable {M : Machine α} {B : Nat} {s t u : α} {n m : Nat}

theorem join (a : Path M B s n t) (b : Path M B t m u) : Path M B s (n+m) u := by
  induction a with
  | refl => simpa
  | step l h _ ih => rw [Nat.succ_add]; exact .step l h (ih b)

def iterate (f : α → α) : Nat → α → α
  | 0, x => x
  | i+1, x => iterate f i (f x)

theorem result (p : Path M B s n t) : iterate M.tick n s = t := by
  induction p with
  | refl => rfl
  | step _ _ _ ih => exact ih

theorem first (p : Path M B s n t) (j : Nat) (lt : j < n) :
    M.halt (iterate M.tick j s) = false := by
  induction p generalizing j with
  | refl => omega
  | step h _ _ ih =>
    cases j with
    | zero => exact h
    | succ i => exact ih i (by omega)

/-- A fuel limit need not force padding after a short row. -/
def execute (A : Machine α) : Nat → α → α
  | 0, x => x
  | i+1, x => if A.halt x then x else execute A i (A.tick x)

theorem stops (p : Path M B s n t) (h : M.halt t = true) (le : n ≤ m) :
    execute M m s = t := by
  induction p generalizing m with
  | refl => cases m <;> simp [execute,h]
  | step live _ _ ih =>
    cases m with
    | zero => omega
    | succ m => rw [execute,if_neg (by simp [live])]; exact ih h (by omega)

end ATL.Complexity.WordPath
