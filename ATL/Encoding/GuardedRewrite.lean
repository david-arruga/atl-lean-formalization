import ATL.Encoding.GuardedCompression

/-! Simultaneous substitution in an ordered first-match program.
The replacement for an atom is constructed once for each occurrence.
Preserve the order of the rules, all targets and the fallback. -/
namespace ATL.Encoding.Guarded.Compression
variable {k q : Nat} (f : Fin k → Nat → Bill (Guard k))

/-- Charge one case and one constructor or substitution call. -/
def rewriteGuard : Guard k → Bill (Guard k)
  | .top => ⟨.top,2⟩
  | .atom a v =>
    let t := f a v
    ⟨t.out,t.cost + 2⟩
  | .neg g =>
    let t := rewriteGuard g
    ⟨.neg t.out,t.cost + 2⟩
  | .conj g h =>
    let t := rewriteGuard g
    let u := rewriteGuard h
    ⟨.conj t.out u.out,t.cost + u.cost + 2⟩
  | .disj g h =>
    let t := rewriteGuard g
    let u := rewriteGuard h
    ⟨.disj t.out u.out,t.cost + u.cost + 2⟩

theorem rewriteGuard_eval (g : Guard k) (j i : Fin k → Nat)
    (ok : ∀ a v, (f a v).out.eval j = true ↔ i a = v) :
    (rewriteGuard f g).out.eval j = g.eval i := by
  induction g with
  | atom a v => exact Bool.eq_iff_iff.mpr ((ok a v).trans beq_iff_eq.symm)
  | _ => simp only [rewriteGuard,Guard.eval, *]

theorem rewriteGuard_size (g : Guard k) (h : ∀ a v, (f a v).out.size ≤ (f a v).cost) :
    (rewriteGuard f g).out.size ≤ (rewriteGuard f g).cost := by
  induction g with
  | atom a v => exact Nat.le_trans (h a v) (Nat.le_add_right _ _)
  | _ => simp only [rewriteGuard,Guard.size] <;> omega

theorem rewriteGuard_cost (g : Guard k) (K : Nat) (h : ∀ a v, (f a v).cost ≤ K) :
    (rewriteGuard f g).cost ≤ (K+8)*g.size := by
  induction g with
  | atom a v =>
    have := h a v
    simp only [rewriteGuard,Guard.size,Nat.mul_one]
    omega
  | _ => simp only [rewriteGuard,Guard.size,Nat.mul_add,Nat.mul_one] <;> omega

/-- One list case, one pair read and two output constructors per rule. -/
def rewriteRules : Rules k q → Bill (Rules k q)
  | [] => ⟨[],1⟩
  | (g,v) :: xs =>
    let t := rewriteGuard f g
    let u := rewriteRules xs
    ⟨(t.out,v) :: u.out,t.cost + u.cost + 4⟩

theorem rewriteRules_eval (xs : Rules k q) (fallback : Fin q) (j i : Fin k → Nat)
    (ok : ∀ a v, (f a v).out.eval j = true ↔ i a = v) :
    choose j fallback (rewriteRules f xs).out = choose i fallback xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨g,v⟩ := x
    simp only [rewriteRules,choose,rewriteGuard_eval f g j i ok,ih]

theorem rewriteRules_size (xs : Rules k q) (h : ∀ a v, (f a v).out.size ≤ (f a v).cost) :
    weight (rewriteRules f xs).out ≤ (rewriteRules f xs).cost := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    obtain ⟨g,v⟩ := x
    have := rewriteGuard_size f g h
    simp only [rewriteRules,weight]
    omega

theorem rewriteRules_cost (xs : Rules k q) (K : Nat) (h : ∀ a v, (f a v).cost ≤ K) :
    (rewriteRules f xs).cost ≤ (K+8)*weight xs + 1 := by
  induction xs with
  | nil => simp [rewriteRules,weight]
  | cons x xs ih =>
    obtain ⟨g,v⟩ := x
    have := rewriteGuard_cost f g K h
    simp only [rewriteRules,weight,Nat.mul_add,Nat.mul_one]
    omega

/-- Read the two program fields and allocate a program. -/
def rewriteProgram (r : Program k q) : Bill (Program k q) :=
  let t := rewriteRules f r.rules
  ⟨⟨t.out,r.fallback⟩,t.cost + 3⟩

theorem rewriteProgram_eval (r : Program k q) (j i : Fin k → Nat)
    (ok : ∀ a v, (f a v).out.eval j = true ↔ i a = v) :
    choose j (rewriteProgram f r).out.fallback (rewriteProgram f r).out.rules =
      choose i r.fallback r.rules :=
  rewriteRules_eval f r.rules r.fallback j i ok

theorem rewriteProgram_size (r : Program k q)
    (h : ∀ a v, (f a v).out.size ≤ (f a v).cost) :
    (rewriteProgram f r).out.size ≤ (rewriteProgram f r).cost := by
  have := rewriteRules_size f r.rules h
  simp only [rewriteProgram,Program.size]
  omega

theorem rewriteProgram_cost (r : Program k q) (K : Nat) (h : ∀ a v, (f a v).cost ≤ K) :
    (rewriteProgram f r).cost ≤ (K+8)*r.size := by
  have := rewriteRules_cost f r.rules K h
  simp only [rewriteProgram,Program.size,Nat.mul_add]
  omega

end ATL.Encoding.Guarded.Compression
