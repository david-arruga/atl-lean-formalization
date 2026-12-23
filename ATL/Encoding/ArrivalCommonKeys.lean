import ATL.Encoding.ArrivalCommonMinimum

/-! Every start sees a different numbered row. A table expanding to
the same list of rows must pay for a separate key for each such row,
even if it renumbers keys or keeps unreachable dictionary entries. -/
namespace ATL.Encoding.Listed.Forward.Common.Minimum

theorem distinct (x : GameInput) (s t : State x) (eq : row x s = row x t) : s = t := by
  let a : Player x := ⟨0,x.players.property⟩
  let i : Act x s a := ⟨0,x.game.moves_pos s a⟩
  obtain ⟨u,h⟩ := x.game.toModel.cell_nonempty s a i
  have m : proposal x s a i ∈ (row x s).moves a :=
    List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩
  rw [eq] at m
  obtain ⟨j,_,e⟩ := List.mem_map.mp m
  have n : x.game.number u ∈ proposal x t a j := by
    rw [e,member,x.game.lookup_number]
    exact h
  have h' := (member x t a j _).mp n
  rw [x.game.lookup_number] at h'
  obtain ⟨v,_,rfl⟩ := h
  obtain ⟨w,_,r⟩ := h'
  cases r
  rfl

theorem subset_sum {α : Type} (f : α → Nat) (l r : List α) (nd : l.Nodup)
    (sub : l ⊆ r) : (l.map f).sum ≤ (r.map f).sum := by
  induction l generalizing r with
  | nil => simp
  | cons a l ih =>
    obtain ⟨b,c,rfl⟩ := List.append_of_mem (sub (List.mem_cons_self ..))
    obtain ⟨ha,hl⟩ := List.nodup_cons.mp nd
    have rest : l ⊆ b ++ c := by
      intro i hi
      have h := sub (List.mem_cons_of_mem a hi)
      simp only [List.mem_append,List.mem_cons] at h ⊢
      rcases h with h | rfl | h
      · exact .inl h
      · exact (ha hi).elim
      · exact .inr h
    have bound := ih _ hl rest
    simp only [List.map_append,List.map_cons,List.sum_append,List.sum_cons] at bound ⊢
    omega

theorem inject_sum {m n : Nat} (f : Fin m → Fin n)
    (inj : ∀ i j, f i = f j → i = j) (cost : Fin n → Nat) :
    ((List.finRange m).map fun i => cost (f i)).sum ≤ ((List.finRange n).map cost).sum := by
  have nd : ((List.finRange m).map f).Nodup :=
    List.Pairwise.map f (fun i j ne e => ne (inj i j e)) (List.nodup_finRange _)
  have h := subset_sum cost _ (List.finRange n) nd (fun _ _ => List.mem_finRange _)
  rw [List.map_map] at h
  exact h

theorem key_count {m n : Nat} (f : Fin m → Fin n)
    (inj : ∀ i j, f i = f j → i = j) : m ≤ n := by
  simpa [List.map_const',List.sum_replicate_nat] using inject_sum f inj (fun _ => 1)

end ATL.Encoding.Listed.Forward.Common.Minimum
