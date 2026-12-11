namespace ATL

theorem eraseDups_spec [DecidableEq α] (xs : List α) :
    xs.eraseDups.Nodup ∧ xs.eraseDups.length ≤ xs.length := by
  match xs with
  | [] => exact ⟨.nil, Nat.le_refl _⟩
  | a :: tail =>
    rw [List.eraseDups_cons, List.nodup_cons]
    obtain ⟨nd, size⟩ := eraseDups_spec (tail.filter fun b => !b == a)
    refine ⟨⟨?_, nd⟩, Nat.succ_le_succ (Nat.le_trans size (List.length_filter_le ..))⟩
    intro mem
    have := (List.mem_filter.mp (List.mem_eraseDups.mp mem)).2
    simpa using this
termination_by xs.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le ..)

/-- Enumerate selections in the order of the input list. -/
def subsets : List α → List (List α)
  | [] => [[]]
  | x :: xs =>
    let rest := subsets xs
    rest ++ rest.map (x :: ·)

theorem filter_mem_subsets (xs : List α) (test : α → Bool) :
    xs.filter test ∈ subsets xs := by
  induction xs with
  | nil => simp [subsets]
  | cons x xs ih =>
    cases h : test x <;> simp [h, subsets, ih]

theorem subsets_length (xs : List α) : (subsets xs).length = 2 ^ xs.length := by
  induction xs <;> simp_all [subsets, Nat.pow_succ, Nat.mul_two]

theorem subset_of_mem_subsets {xs ys : List α} (hy : ys ∈ subsets xs) :
    ∀ x ∈ ys, x ∈ xs := by
  induction xs generalizing ys with
  | nil => simp [subsets] at hy; simp [hy]
  | cons a xs ih =>
    simp only [subsets, List.mem_append, List.mem_map] at hy
    rcases hy with h | ⟨zs,h,rfl⟩
    · exact fun x hx => List.mem_cons_of_mem _ (ih h x hx)
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · simp
      · exact List.mem_cons_of_mem _ (ih h x hx)

end ATL
