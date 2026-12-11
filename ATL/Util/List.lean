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

end ATL
