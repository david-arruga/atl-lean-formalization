import ATL.Encoding.GuardedRow

/-! LMO08 Theorem 4.2(6), listed proposals to guarded rows. Generate
one rule per destination, in increasing order. Read the player's menu
by index and scan its list once for each destination. No enumeration
of joint moves and no supplied resolver are needed. Costs use word
indices, persistent lists and one indexed read per player and target. -/
namespace ATL.Encoding.Guarded.FromATS
variable {k p q : Nat}

/-- A full scan tests each menu entry, including repeated destinations.
Three units per probe visit cover the list test, comparison and Boolean
combination. Five more cover the menu case, index increment, conditional
and at most two guard constructors. An empty disjunction is false. -/
def options (a : Fin k) (t : Fin q) : List (List (Fin q)) → Nat → Bill (Guard k)
  | [], _ => ⟨.neg .top,3⟩
  | x :: xs, i =>
    let hit := Listed.probe t x
    let tail := options a t xs (i+1)
    ⟨if hit.1 then .disj (.atom a i) tail.out else tail.out,
      3 * hit.2 + tail.cost + 5⟩

theorem options_iff (a : Fin k) (t : Fin q) (xs : List (List (Fin q))) (i : Nat)
    (w : Fin k → Nat) :
    (options a t xs i).out.eval w = true ↔
      ∃ j : Fin xs.length, w a = i + j.val ∧ t ∈ xs.get j := by
  induction xs generalizing i with
  | nil => simp [options,Guard.eval]
  | cons x xs ih =>
    rw [options]
    change _ ↔ ∃ j : Fin (xs.length+1), w a = i + j.val ∧ t ∈ (x :: xs).get j
    rw [Fin.exists_fin_succ]
    cases e : (Listed.probe t x).1 with
    | false =>
      have h : t ∉ x := fun m => Bool.false_ne_true (e.symm.trans ((Listed.probe_spec _ _).mpr m))
      simp [ih,h,List.get_eq_getElem,Nat.add_comm,Nat.add_left_comm]
    | true =>
      have h := (Listed.probe_spec t x).mp e
      simp [Guard.eval,ih,h,List.get_eq_getElem,Nat.add_comm,Nat.add_left_comm]

theorem options_cost (a : Fin k) (t : Fin q) (xs : List (List (Fin q))) (i : Nat) :
    (options a t xs i).cost = 3 * Listed.mass xs + 8 * xs.length + 3 := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih =>
    simp only [options,Listed.probe_cost,ih,Listed.mass,List.map_cons,List.sum_cons,
      List.length_cons]
    omega

theorem options_size (a : Fin k) (t : Fin q) (xs : List (List (Fin q))) (i : Nat) :
    (options a t xs i).out.size ≤ (options a t xs i).cost := by
  induction xs generalizing i with
  | nil => exact Nat.le_succ _
  | cons x xs ih =>
    have u := ih (i+1)
    simp only [options]
    split <;> first | omega | simp only [Guard.size]; omega

/-- Each player costs one list inspection, one menu access, and one AND
gate in addition to the scan above. The empty conjunction is true. -/
def guard (r : Listed.Row k p q) (t : Fin q) : List (Fin k) → Bill (Guard k)
  | [] => ⟨.top,2⟩
  | a :: as =>
    let current := options a t (r.moves a) 0
    let tail := guard r t as
    ⟨.conj current.out tail.out,current.cost + tail.cost + 3⟩

variable (r : Listed.Row k p q)

theorem options_selected (t : Fin q) (j : r.Profile) (a : Fin k) :
    (options a t (r.moves a) 0).out.eval (values j) = true ↔ r.allows a (j a) t := by
  rw [options_iff]
  change (∃ i : Fin (r.moves a).length, (j a).val = 0 + i.val ∧ t ∈ (r.moves a).get i) ↔ _
  simp only [Nat.zero_add]
  constructor
  · rintro ⟨i,e,h⟩
    have u : (j a : Fin (r.moves a).length) = i := Fin.ext e
    exact u.symm ▸ h
  · exact fun h => ⟨j a,rfl,h⟩

theorem guard_iff (t : Fin q) (j : r.Profile) (as : List (Fin k)) :
    (guard r t as).out.eval (values j) = true ↔ ∀ a ∈ as, r.allows a (j a) t := by
  induction as with
  | nil => simp [guard,Guard.eval]
  | cons a as ih => simp [guard,Guard.eval,ih,options_selected]

theorem guard_common (t : Fin q) (j : r.Profile) :
    (guard r t (List.finRange k)).out.eval (values j) = true ↔ r.common j t := by
  simp [guard_iff,Listed.Row.common]

theorem guard_size (t : Fin q) (as : List (Fin k)) :
    (guard r t as).out.size ≤ (guard r t as).cost := by
  induction as with
  | nil => exact Nat.le_succ _
  | cons a as ih =>
    have u := options_size a t (r.moves a) 0
    simp only [guard,Guard.size]
    omega

theorem guard_cost (t : Fin q) (as : List (Fin k)) :
    (guard r t as).cost =
      3 * (as.map fun a => Listed.mass (r.moves a)).sum +
      8 * (as.map fun a => (r.menus a).val).sum + 6 * as.length + 2 := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    simp only [guard,options_cost,List.map_cons,List.sum_cons,List.length_cons,ih]
    change _ = _ + 8 * ((r.moves a).length + _) + _ + _
    omega

theorem players_le : k ≤ Listed.choices r.menus := by
  have aux (as : List (Fin k)) : as.length ≤ (as.map fun a => (r.menus a).val).sum := by
    induction as with
    | nil => exact Nat.le_refl _
    | cons a as ih =>
      have h : 0 < (r.menus a).val := r.positive a
      simp only [List.length_cons,List.map_cons,List.sum_cons]
      omega
  simpa only [List.length_finRange,Listed.choices] using aux (List.finRange k)

theorem guard_le (ok : r.Valid) (t : Fin q) :
    (guard r t (List.finRange k)).cost ≤ 17 * r.weight + 2 := by
  rw [guard_cost,List.length_finRange]
  change 3 * r.weight + 8 * Listed.choices r.menus + 6*k + 2 ≤ _
  have := players_le r
  have := r.choices_le ok
  omega

/-- Materialize the destination rules in the input order. Each rule
uses one list test, a pair and a cons beyond its guard. -/
def rules (as : List (Fin k)) : List (Fin q) → Bill (Rules k q)
  | [] => ⟨[],1⟩
  | t :: ts =>
    let g := guard r t as
    let tail := rules as ts
    ⟨(g.out,t) :: tail.out,g.cost + tail.cost + 3⟩

theorem rules_out (as : List (Fin k)) (ts : List (Fin q)) :
    (rules r as ts).out = ts.map fun t => ((guard r t as).out,t) := by
  induction ts <;> simp [rules, *]

theorem rules_size (as : List (Fin k)) (ts : List (Fin q)) :
    weight (rules r as ts).out ≤ (rules r as ts).cost := by
  induction ts with
  | nil => exact Nat.le_succ _
  | cons t ts ih =>
    have u := guard_size r t as
    simp only [rules,weight]
    omega

theorem rules_cost (ok : r.Valid) (ts : List (Fin q)) :
    (rules r (List.finRange k) ts).cost ≤ ts.length * (17 * r.weight + 5) + 1 := by
  induction ts with
  | nil => simp [rules]
  | cons t ts ih =>
    have h := guard_le r ok t
    simp only [rules,List.length_cons,Nat.succ_mul ts.length]
    omega

/-- Under the singleton law, the only successful guard is the
unique common destination. First-match semantics gives this result for
any ordering covering it, independently of the fallback. -/
theorem rules_choose (ok : r.Valid) (s u : Fin q) (j : r.Profile) (ts : List (Fin q))
    (h : r.target s j ∈ ts) :
    choose (values j) u (rules r (List.finRange k) ts).out = r.target s j := by
  induction ts with
  | nil => exact False.elim (List.not_mem_nil h)
  | cons t ts ih =>
    rw [rules]
    simp only [choose]
    split
    · rename_i e
      exact (r.singleton ok s j t).mp ((guard_common r t j).mp e)
    · rename_i e
      apply ih
      exact (List.mem_cons.mp h).resolve_left fun b =>
        e ((guard_common r t j).mpr ((r.singleton ok s j t).mpr b.symm))

/-- Count a terminating test and, at each step, the loop condition,
decrement and cons. -/
def indices (n : Nat) : Bill (List (Fin n)) :=
  Fin.foldr n (fun i t => ⟨i :: t.out,t.cost + 3⟩) ⟨[],1⟩

theorem indices_spec (n : Nat) : indices n = ⟨List.finRange n,3*n+1⟩ := by
  have aux {X : Type} (n : Nat) (f : Fin n → X) :
      Fin.foldr n (fun i (t : Bill (List X)) => ⟨f i :: t.out,t.cost + 3⟩) ⟨[],1⟩ =
        ⟨List.ofFn f,3*n+1⟩ := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Fin.foldr_succ,List.ofFn_succ,ih (fun i => f i.succ)]
      simp only [Bill.mk.injEq,true_and]
      omega
  exact aux n id

/-- Generate the player and destination lists once. The last two
units reserve space for the program and the unconditional fallback. -/
def compile (s : Fin q) : Bill (Program k q) :=
  let as := indices k
  let ts := indices q
  let rs := rules r as.out ts.out
  ⟨⟨rs.out,s⟩,as.cost + ts.cost + rs.cost + 2⟩

theorem compile_order (s : Fin q) :
    (compile r s).out.rules =
      (List.finRange q).map fun t => ((guard r t (List.finRange k)).out,t) := by
  simp only [compile,indices_spec,rules_out]

theorem compile_run (ok : r.Valid) (s : Fin q) (j : r.Profile) :
    (compile r s).out.run j = r.target s j := by
  simp only [Program.run,compile,indices_spec]
  exact rules_choose r ok s s j _ (List.mem_finRange _)

theorem compile_common (ok : r.Valid) (s : Fin q) (j : r.Profile) (t : Fin q) :
    r.common j t ↔ t = (compile r s).out.run j := by
  rw [compile_run r ok]
  exact r.singleton ok s j t

theorem compile_size (s : Fin q) : (compile r s).out.size ≤ (compile r s).cost := by
  have h := rules_size r (indices k).out (indices q).out
  simp only [compile,Program.size]
  omega

theorem compile_cost (ok : r.Valid) (s : Fin q) :
    (compile r s).cost ≤ 20 * (q+1) * (r.weight+1) := by
  have h := rules_cost r ok (List.finRange q)
  rw [List.length_finRange,Nat.mul_add,← Nat.mul_assoc,Nat.mul_comm q 17,
    Nat.mul_assoc,Nat.mul_comm q 5] at h
  have b := Nat.le_trans (players_le r) (r.choices_le ok)
  simp only [compile,indices_spec]
  rw [Nat.mul_assoc 20,Nat.add_mul,Nat.one_mul,Nat.mul_add q,Nat.mul_one]
  omega

/-- Semantic packaging. Menus and labels are unchanged. The cost
above is for building the program from the indexed lists. -/
def row (s : Fin q) : Row k p q := ⟨r.labels,r.menus,(compile r s).out⟩

theorem expand_row (ok : r.Valid) (s : Fin q) :
    (row r s).expand = r.compiled s := by
  have e : (fun j : r.Profile => (compile r s).out.run j) = r.target s :=
    funext (compile_run r ok s)
  unfold Row.expand row Listed.Row.compiled
  exact congrArg (GameRow.mk r.labels r.menus) e

end ATL.Encoding.Guarded.FromATS
