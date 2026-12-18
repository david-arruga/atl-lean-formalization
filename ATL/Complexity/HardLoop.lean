import ATL.Complexity.HardPrefix

/-! A right-associated conjunction in prefix order has an increasing
left-to-right emission loop. The terminal tautology is printed once. -/
namespace ATL.Complexity.HardLoop
open HardPrefix HardLogic Encoding
variable {σ : Type} {p n a : Nat} (emit : σ → Bool → σ)
variable {α : Type}

def pair (u v : σ → σ) := inv emit (alt emit (inv emit u) (inv emit v))
def arrow (u v : σ → σ) := alt emit (inv emit u) v
def truth (i : Fin p) := alt emit (sym emit i) (inv emit (sym emit i))
def someNext (u : σ → σ) := inv emit (step emit (inv emit u))
def front (u : σ → σ) := pair emit u id
def many (i : Fin p) (xs : List α) (run : α → σ → σ) (z : σ) :=
  truth emit i (xs.foldl (fun s x => front emit (run x) s) z)
def pick (i : Fin p) (xs : List α) (run : α → σ → σ) :=
  inv emit (many emit i xs (fun x => inv emit (run x)))

def scan (i : Fin p) (d : Nat) (run : Nat → σ → σ) (z : σ) :=
  truth emit i (d.fold (fun j _ s => front emit (run j) s) z)
def select (i : Fin p) (d : Nat) (run : Nat → σ → σ) :=
  inv emit (scan emit i d (fun j => inv emit (run j)))

variable {emit} {f g : F p} {u v : σ → σ}

theorem conjunction (h : Writes emit u f) (k : Writes emit v g) :
    Writes emit (pair emit u v) (both f g) :=
  negative (choice (negative h) (negative k))

theorem implies (h : Writes emit u f) (k : Writes emit v g) :
    Writes emit (arrow emit u v) (imp f g) := choice (negative h) k

theorem tautology (emit : σ → Bool → σ) (i : Fin p) :
    Writes emit (truth emit i) (top i) := choice (symbol emit i) (negative (symbol emit i))

theorem existsNext (h : Writes emit u f) : Writes emit (someNext emit u) (ex f) :=
  negative (nextAll (negative h))

theorem allList {i : Fin p} {xs : List α} {run : α → σ → σ} {body : α → F p}
    (h : ∀ x ∈ xs, Writes emit (run x) (body x)) :
    Writes emit (many emit i xs run) (every i xs body) := by
  induction xs with
  | nil => exact tautology emit i
  | cons x xs ih =>
    exact conjunction (h x (by simp)) (ih fun y hy => h y (by simp [hy]))

theorem anyList {i : Fin p} {xs : List α} {run : α → σ → σ} {body : α → F p}
    (h : ∀ x ∈ xs, Writes emit (run x) (body x)) :
    Writes emit (pick emit i xs run) (anyOf i xs body) :=
  negative (allList fun x hx => negative (h x hx))

theorem increasing (d : Nat) (run : Nat → σ → σ) (z : σ) :
    d.fold (fun j _ s => run j s) z = (List.range d).foldl (fun s j => run j s) z := by
  induction d with
  | zero => rfl
  | succ d ih => simp only [Nat.fold_succ,List.range_succ,List.foldl_append,ih]; rfl

theorem allRange {i : Fin p} {d : Nat} {run : Nat → σ → σ} {body : Nat → F p}
    (h : ∀ j < d, Writes emit (run j) (body j)) :
    Writes emit (scan emit i d run) (every i (List.range d) body) := by
  have eq : scan emit i d run = many emit i (List.range d) run := by
    funext z
    exact congrArg (truth emit i) (increasing d (fun j => front emit (run j)) z)
  rw [eq]
  exact allList fun j hj => h j (List.mem_range.mp hj)

theorem anyRange {i : Fin p} {d : Nat} {run : Nat → σ → σ} {body : Nat → F p}
    (h : ∀ j < d, Writes emit (run j) (body j)) :
    Writes emit (select emit i d run) (anyOf i (List.range d) body) :=
  negative (allRange fun j hj => negative (h j hj))

end ATL.Complexity.HardLoop
