import ATL.Encoding.ListedEndpoint

/-! Extensional move families for LMO08 Definition 2.3. -/
namespace ATL.Encoding.Listed.Sets
variable {q : Nat}

def support (xs : List (Fin q)) :=
  (List.finRange q).filter fun t => decide (t ∈ xs)

theorem member (t : Fin q) (xs : List (Fin q)) : t ∈ support xs ↔ t ∈ xs := by
  simp [support]

theorem same (xs ys : List (Fin q)) :
    support xs = support ys ↔ ∀ t, t ∈ xs ↔ t ∈ ys := by
  constructor
  · intro h t
    rw [← member t xs,h,member]
  · intro h
    apply List.filter_congr
    intro t _
    simp [h t]

theorem distinct (xs : List (Fin q)) : (support xs).Nodup :=
  List.Nodup.sublist List.filter_sublist (List.nodup_finRange _)

theorem cardinal (xs : List (Fin q)) (h : xs.Nodup) :
    (support xs).length = xs.length := by
  apply List.Perm.length_eq
  exact (List.perm_ext_iff_of_nodup (distinct xs) h).mpr (fun t => member t xs)

def moves : List (List (Fin q)) → List (List (Fin q))
  | [] => []
  | x :: xs =>
    let ys := moves xs
    if support x ∈ ys then ys else support x :: ys

theorem occurs (xs : List (List (Fin q))) (y : List (Fin q)) :
    y ∈ moves xs ↔ y ∈ xs.map support := by
  induction xs with
  | nil => simp [moves]
  | cons x xs ih =>
    rw [moves,List.map_cons,List.mem_cons]
    split
    · rename_i h
      rw [← ih]
      exact ⟨Or.inr,fun e => e.elim (fun eq => eq.symm ▸ h) id⟩
    · rw [List.mem_cons,ih]

theorem family (xs : List (List (Fin q))) : (moves xs).Nodup := by
  induction xs with
  | nil => simp [moves]
  | cons x xs ih => rw [moves]; split <;> simp [*]

def Simple (xs : List (List (Fin q))) :=
  (∀ x ∈ xs, x.Nodup) ∧ (xs.map support).Nodup

theorem simple_moves (xs : List (List (Fin q))) : Simple (moves xs) := by
  have fix : (moves xs).map support = moves xs := by
    conv => rhs; rw [← List.map_id (moves xs)]
    apply List.map_congr_left
    intro y hy
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp ((occurs xs y).mp hy)
    exact (same _ _).mpr (fun t => member t x)
  refine ⟨?_,fix.symm ▸ family xs⟩
  intro y hy
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp ((occurs xs y).mp hy)
  exact distinct x

theorem mass_le (xs : List (List (Fin q))) : mass (moves xs) ≤ mass xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    have le := (distinct x).length_le_of_subset (fun t h => (member t x).mp h)
    unfold mass at *
    rw [moves]
    split <;> simp only [List.map_cons,List.sum_cons] <;> omega

theorem mass_eq (xs : List (List (Fin q))) (h : Simple xs) : mass (moves xs) = mass xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨all,nd⟩ := h
    rw [List.map_cons,List.nodup_cons] at nd
    have e := ih ⟨fun y hy => all y (by simp [hy]),nd.2⟩
    have no := mt (occurs xs (support x)).mp nd.1
    unfold mass at *
    simp only [moves,if_neg no,List.map_cons,List.sum_cons,e,cardinal x (all x (by simp))]

end ATL.Encoding.Listed.Sets
