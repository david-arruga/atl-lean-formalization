import ATL.Encoding.GuardedCompression

/-! Transport an action test to a list of representatives. Distinct
positions can name the same old move, so include every matching index.
A test with no matching position reduces to the negation of truth. -/
namespace ATL.Encoding.Guarded.Compression
variable {k d : Nat} (a : Fin k) (v : Nat)

/-- Per cell charge a list case, a word comparison, a branch and
an increment. Each match also allocates an atom and a disjunction.
The terminal case allocates two constructors. -/
def atomFrom : List (Fin d) → Nat → Bill (Guard k)
  | [], _ => ⟨.neg .top,3⟩
  | x :: xs, off =>
    let t := atomFrom xs (off+1)
    if x.val = v then ⟨.disj (.atom a off) t.out,6 + t.cost⟩
    else ⟨t.out,4 + t.cost⟩

theorem atomFrom_before (xs : List (Fin d)) (off : Nat) (j : Fin k → Nat) (h : j a < off) :
    (atomFrom a v xs off).out.eval j = false := by
  induction xs generalizing off with
  | nil => rfl
  | cons x xs ih =>
    rw [atomFrom]
    have t := ih (off+1) (by omega)
    split <;> simp [Guard.eval,t,show j a ≠ off by omega]

theorem atomFrom_at (xs : List (Fin d)) (off : Nat) (j : Fin k → Nat)
    (i : Nat) (u : i < xs.length) (e : j a = off+i) :
    (atomFrom a v xs off).out.eval j = true ↔ xs[i].val = v := by
  induction xs generalizing off i with
  | nil => simp at u
  | cons x xs ih =>
    rw [atomFrom]
    cases i with
    | zero =>
      have t := atomFrom_before a v xs (off+1) j (by omega)
      split <;> simp_all [Guard.eval]
    | succ i =>
      have h := ih (off+1) i (by simp at u; omega) (by omega)
      have ne : j a ≠ off := by omega
      split <;> simp only [Guard.eval, Bool.or_eq_true,beq_iff_eq,
        ne,false_or,List.getElem_cons_succ,h]

theorem atomFrom_size (xs : List (Fin d)) (off : Nat) :
    (atomFrom a v xs off).out.size ≤ (atomFrom a v xs off).cost := by
  induction xs generalizing off with
  | nil => exact (by decide : 2 ≤ 3)
  | cons x xs ih =>
    have := ih (off+1)
    rw [atomFrom]
    split <;> simp only [Guard.size] <;> omega

theorem atomFrom_cost (xs : List (Fin d)) (off : Nat) :
    (atomFrom a v xs off).cost ≤ 6*xs.length+3 := by
  induction xs generalizing off with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    have := ih (off+1)
    rw [atomFrom,List.length_cons]
    split <;> dsimp only <;> omega

def restrictAtom (xs : List (Fin d)) := atomFrom a v xs 0

theorem restrictAtom_eval (xs : List (Fin d)) (j : Fin k → Nat) (h : j a < xs.length) :
    (restrictAtom a v xs).out.eval j = true ↔ xs[j a].val = v :=
  atomFrom_at a v xs 0 j (j a) h (by omega)

theorem restrictAtom_size (xs : List (Fin d)) :
    (restrictAtom a v xs).out.size ≤ (restrictAtom a v xs).cost :=
  atomFrom_size a v xs 0

theorem restrictAtom_cost (xs : List (Fin d)) :
    (restrictAtom a v xs).cost ≤ 12*(xs.length+1) :=
  Nat.le_trans (atomFrom_cost a v xs 0) (by omega)

end ATL.Encoding.Guarded.Compression
