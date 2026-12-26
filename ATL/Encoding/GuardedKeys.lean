import ATL.Encoding.GuardedRow

/-! Explicit keys to ordered guards, LMO08 Theorem 4.2(1).
The input is a list of profile–destination pairs. Each coordinate
of a stored profile is available by an indexed read. The bounds
concern this keyed format, with menus and labels retained by reference.
They exclude generating keys from a packed array of destinations. -/
namespace ATL.Encoding.Guarded.FromExplicit
variable {k p q : Nat} {d : Menus k}

/-- One loop test and a top node at zero. Each step charges the
loop test, decrement, coordinate read, atom and conjunction. -/
def keyPrefix (u : Joint d) : (i : Nat) → i ≤ k → Bill (Guard k)
  | 0, _ => ⟨.top,2⟩
  | i+1, h =>
    let a : Fin k := ⟨i,h⟩
    let t := keyPrefix u i (Nat.le_of_succ_le h)
    ⟨.conj (.atom a (u a).val) t.out,t.cost + 5⟩

theorem prefix_eval (u j : Joint d) (i : Nat) (h : i ≤ k) :
    (keyPrefix u i h).out.eval (values j) = true ↔
      ∀ a : Fin k, a.val < i → j a = u a := by
  induction i with
  | zero => simp [keyPrefix,Guard.eval]
  | succ i ih =>
    simp only [keyPrefix,Guard.eval,Bool.and_eq_true,beq_iff_eq,ih]
    constructor
    · rintro ⟨a,b⟩ x hx
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hx) with e|lt
      · have : x = (⟨i,h⟩ : Fin k) := Fin.ext e
        subst x
        exact Fin.ext a
      · exact b x lt
    · exact fun b =>
        ⟨congrArg Fin.val (b ⟨i,h⟩ (Nat.lt_succ_self _)),fun x hx => b x (Nat.lt_succ_of_lt hx)⟩

theorem prefix_count (u : Joint d) (i : Nat) (h : i ≤ k) :
    (keyPrefix u i h).out.size = 2*i+1 ∧ (keyPrefix u i h).cost = 5*i+2 := by
  induction i with
  | zero => exact ⟨rfl,rfl⟩
  | succ i ih =>
    have t := ih (Nat.le_of_succ_le h)
    simp only [keyPrefix,Guard.size,t.1,t.2]
    omega

def key (u : Joint d) := keyPrefix u k (Nat.le_refl k)

theorem key_eval (u j : Joint d) :
    (key u).out.eval (values j) = true ↔ j = u := by
  rw [key,prefix_eval]
  exact ⟨fun h => funext fun a => h a a.isLt,fun e a _ => congrFun e a⟩

theorem key_count (u : Joint d) :
    (key u).out.size = 2*k+1 ∧ (key u).cost = 5*k+2 :=
  prefix_count u k (Nat.le_refl k)

/-- Read each list cell and its pair, then write one pair and one
list cell. Preserve the order, including repeated bindings. -/
def emit : List (Joint d × Fin q) → Bill (Rules k q)
  | [] => ⟨[],1⟩
  | (u,v) :: xs =>
    let g := key u
    let t := emit xs
    ⟨(g.out,v) :: t.out,g.cost + t.cost + 4⟩

theorem emit_count (xs : List (Joint d × Fin q)) :
    weight (emit xs).out = (2*k+2)*xs.length ∧
    (emit xs).cost = (5*k+6)*xs.length + 1 := by
  induction xs with
  | nil => simp [emit,weight]
  | cons x xs ih =>
    obtain ⟨u,v⟩ := x
    simp only [emit,weight,(key_count u).1,(key_count u).2,ih.1,ih.2,
      List.length_cons,Nat.mul_succ]
    omega

/-- Two slots for the program and the unconditional destination. -/
def compile (fallback : Fin q) (xs : List (Joint d × Fin q)) : Bill (Program k q) :=
  let t := emit xs
  ⟨⟨t.out,fallback⟩,t.cost + 2⟩

theorem compile_count (fallback : Fin q) (xs : List (Joint d × Fin q)) :
    (compile fallback xs).out.size = (2*k+2)*xs.length + 2 ∧
    (compile fallback xs).cost = (5*k+6)*xs.length + 3 := by
  simp only [compile,Program.size,(emit_count xs).1,(emit_count xs).2,and_self]

theorem compile_bounds (fallback : Fin q) (xs : List (Joint d × Fin q)) :
    (compile fallback xs).out.size ≤ (compile fallback xs).cost ∧
    (compile fallback xs).cost ≤ 6*((k+1)*xs.length+1) := by
  have t := compile_count fallback xs
  simp only [t.1,t.2,Nat.add_mul,Nat.one_mul,Nat.mul_assoc,Nat.mul_add,Nat.mul_one]
  omega

/-- A list can be unordered or contain duplicate copies of a binding.
Every listed destination must be correct and each key must occur. -/
def Complete (f : Joint d → Fin q) (xs : List (Joint d × Fin q)) :=
  ∀ j v, (j,v) ∈ xs ↔ v = f j

theorem choose_correct (fallback : Fin q) (xs : List (Joint d × Fin q))
    (j : Joint d) (v : Fin q) (mem : (j,v) ∈ xs)
    (same : ∀ w, (j,w) ∈ xs → w = v) :
    choose (values j) fallback (emit xs).out = v := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    obtain ⟨u,w⟩ := x
    simp only [emit,choose]
    split
    · rename_i e
      rw [key_eval] at e
      subst u
      exact same w List.mem_cons_self
    · rename_i e
      rw [key_eval] at e
      have m := (List.mem_cons.mp mem).resolve_left (fun h => e (Prod.mk.inj h).1)
      exact ih m (fun a h => same a (.tail _ h))

theorem complete_run {f : Joint d → Fin q} {xs : List (Joint d × Fin q)}
    (h : Complete f xs) (fallback : Fin q) (j : Joint d) :
    (compile fallback xs).out.run j = f j :=
  choose_correct fallback xs j _ ((h j _).mpr rfl) (fun w => (h j w).mp)

variable (r : GameRow k p q)

/-- Specification of a complete keyed input in canonical order. -/
def bindings := (fullProfiles r.menus).map fun j => (j,r.next j)

theorem bindings_length : (bindings r).length = entries r.menus := by
  rw [bindings,List.length_map,fullProfiles_length]

theorem bindings_complete : Complete r.next (bindings r) := by
  intro j v
  constructor
  · intro h
    obtain ⟨u,_,e⟩ := List.mem_map.mp h
    cases e
    rfl
  · rintro rfl
    exact List.mem_map.mpr ⟨j,mem_fullProfiles _ j,rfl⟩

theorem run (fallback : Fin q) (j : Joint r.menus) :
    (compile fallback (bindings r)).out.run j = r.next j :=
  complete_run (bindings_complete r) fallback j

theorem bounds (fallback : Fin q) :
    (compile fallback (bindings r)).out.size ≤ (compile fallback (bindings r)).cost ∧
    (compile fallback (bindings r)).cost ≤ 6*((k+1)*entries r.menus+1) := by
  rw [← bindings_length r]
  exact compile_bounds fallback _

def row (fallback : Fin q) : Row k p q :=
  ⟨r.labels,r.menus,(compile fallback (bindings r)).out⟩

theorem expand (fallback : Fin q) : (row r fallback).expand = r := by
  have h : (fun j : Joint r.menus => (compile fallback (bindings r)).out.run j) = r.next :=
    funext (run r fallback)
  exact congrArg (GameRow.mk r.labels r.menus) h

end ATL.Encoding.Guarded.FromExplicit
