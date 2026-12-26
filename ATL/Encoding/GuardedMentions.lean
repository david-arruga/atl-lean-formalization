import ATL.Encoding.GuardedRow

/-! A guard can distinguish a player's moves only by equality with
constants that occur for that player. Count the occurrences jointly
over all players, retaining duplicates and unavailable actions. -/
namespace ATL.Encoding.Guarded.Compression
variable {k q : Nat}

def literals (a : Fin k) : Guard k → List Nat
  | .top => []
  | .atom b v => if a = b then [v] else []
  | .neg g => literals a g
  | .conj g h | .disj g h => literals a g ++ literals a h

def listed (a : Fin k) : Rules k q → List Nat
  | [] => []
  | (g,_) :: xs => literals a g ++ listed a xs

def mentions (r : Program k q) (a : Fin k) := listed a r.rules

/-- Count each guard and the final unconditional guard, omitting
destinations. -/
def formulaSize (r : Program k q) :=
  (r.rules.map fun z => z.1.size).sum + 1

theorem size_pos (g : Guard k) : 0 < g.size := by
  cases g <;> simp [Guard.size]

theorem weight_le (xs : Rules k q) :
    weight xs ≤ 2 * (xs.map fun z => z.1.size).sum := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons a xs ih =>
    obtain ⟨g,t⟩ := a
    have := size_pos g
    simp only [weight,List.map_cons,List.sum_cons]
    omega

theorem size_le (r : Program k q) : r.size ≤ 2 * formulaSize r := by
  have := weight_le r.rules
  unfold Program.size formulaSize
  omega

theorem sum_append (xs : List (Fin k)) (f g : Fin k → List Nat) :
    (xs.map fun a => (f a ++ g a).length).sum =
      (xs.map fun a => (f a).length).sum + (xs.map fun a => (g a).length).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    rw [List.length_append]
    omega

/-- A single occurrence contributes to just one player's list. -/
theorem sum_atom (b : Fin k) (v : Nat) (xs : List (Fin k)) (h : xs.Nodup) :
    (xs.map fun a => (literals a (.atom b v)).length).sum =
      if b ∈ xs then 1 else 0 := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨u,n⟩ := List.nodup_cons.mp h
    rw [List.map_cons,List.sum_cons,ih n]
    by_cases e : a = b
    · subst a
      simp [literals,u]
    · simp [literals,e,Ne.symm e]

theorem literals_le (g : Guard k) :
    ((List.finRange k).map fun a => (literals a g).length).sum ≤ g.size := by
  induction g with
  | top => simp [literals,Guard.size,List.map_const',List.sum_replicate_nat]
  | atom b v =>
    rw [sum_atom b v _ (List.nodup_finRange k),if_pos (List.mem_finRange b)]
    exact Nat.le_refl _
  | neg g ih =>
    simp only [literals,Guard.size]
    exact Nat.le.step ih
  | conj g h ih jh | disj g h ih jh =>
    simp only [literals,Guard.size]
    rw [sum_append]
    exact Nat.le.step (Nat.add_le_add ih jh)

theorem listed_le (xs : Rules k q) :
    ((List.finRange k).map fun a => (listed a xs).length).sum ≤
      (xs.map fun z => z.1.size).sum := by
  induction xs with
  | nil => simp [listed,List.map_const',List.sum_replicate_nat]
  | cons a xs ih =>
    obtain ⟨g,t⟩ := a
    simp only [listed,List.map_cons,List.sum_cons]
    rw [sum_append]
    exact Nat.add_le_add (literals_le g) ih

theorem mentions_lt (r : Program k q) :
    ((List.finRange k).map fun a => (mentions r a).length).sum < formulaSize r :=
  Nat.succ_le_succ (listed_le r.rules)

theorem mentions_le (r : Program k q) :
    ((List.finRange k).map fun a => (mentions r a).length).sum ≤ formulaSize r :=
  Nat.le_of_lt (mentions_lt r)

theorem eval_eq (g : Guard k) (i j : Fin k → Nat)
    (agree : ∀ a, ∀ v ∈ literals a g, (i a = v ↔ j a = v)) :
    g.eval i = g.eval j := by
  induction g with
  | top => rfl
  | atom a v =>
    have h := agree a v (by simp [literals])
    exact Bool.eq_iff_iff.mpr (by simpa [Guard.eval] using h)
  | neg g ih =>
    rw [Guard.eval,Guard.eval,ih agree]
  | conj g h ih jh | disj g h ih jh =>
    simp only [literals] at agree
    have u := ih (fun a v e => agree a v (List.mem_append_left _ e))
    have t := jh (fun a v e => agree a v (List.mem_append_right _ e))
    rw [Guard.eval,Guard.eval,u,t]

theorem choose_eq (xs : Rules k q) (fallback : Fin q) (i j : Fin k → Nat)
    (agree : ∀ a, ∀ v ∈ listed a xs, (i a = v ↔ j a = v)) :
    choose i fallback xs = choose j fallback xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    obtain ⟨g,t⟩ := a
    simp only [listed] at agree
    have u := eval_eq g i j (fun a v e => agree a v (List.mem_append_left _ e))
    have v := ih (fun a v e => agree a v (List.mem_append_right _ e))
    rw [choose,choose,u,v]

theorem invariant (r : Program k q) (i j : Fin k → Nat)
    (agree : ∀ a, ∀ v ∈ mentions r a, (i a = v ↔ j a = v)) :
    choose i r.fallback r.rules = choose j r.fallback r.rules :=
  choose_eq r.rules r.fallback i j agree

end ATL.Encoding.Guarded.Compression
