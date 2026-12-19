import ATL.Encoding.ListedStagingBalance

namespace ATL.Encoding.Listed.Wire.Pull.Arithmetic
open ATL.Complexity.IndexOrder

open Local

variable {α β : Type}

def Cap (j : Job α) := j.work.indexCells ≤ j.trace.bits

theorem free_cap (t : Trace α) : Cap (free t) := Nat.zero_le _

theorem bind_cap {x : Job α} {f : α → Word → Job β}
    (h : Cap x) (k : ∀ a r, Cap (f a r)) : Cap (bindJ x f) := by
  unfold Cap bindJ
  split
  · exact h
  · rename_i a r _
    exact Nat.add_le_add h (k a r)

theorem collect_cap {f : Word → Job α} (h : ∀ u, Cap (f u))
    (scan : Bool) (n : Nat) (u : Word) : Cap (collect scan f n u) := by
  induction n generalizing u with
  | zero => exact free_cap _
  | succ n ih =>
    rw [collect]
    let y := bindJ (f u) fun a v => bindJ (collect scan f n v) fun xs r => free (pureT (a :: xs) r)
    have b : Cap y := bind_cap (h u) fun _ v =>
      bind_cap (ih v) fun _ _ => free_cap _
    change Cap (charge scan (f u) y)
    unfold charge
    split <;> exact b

theorem pack_cap {f : Word → Job α} (h : ∀ u, Cap (f u))
    (n : Nat) (u : Word) : Cap (packJ f n u) := by
  simp only [packJ,Directory.indexed_eq]
  have b := bind_cap (collect_cap h true n u)
    (f := fun xs r => free (if e : xs.length = n then pureT (Field.pack xs e) r else failT))
    (fun _ _ => free_cap _)
  exact b

theorem index_cells (q : Nat) (u : Word) :
    (idx q u).work.indexCells = if indexWidth q ≤ u.length then indexWidth q else 0 := by
  by_cases h : indexWidth q ≤ u.length <;> simp [idx,prefixWork,cut_spec,h]

theorem idx_cap (q : Nat) (u : Word) : Cap (idx q u) := by
  unfold Cap
  rw [index_cells]
  simp only [idx,prefixWork,cut_spec]
  split <;> omega

theorem menu_cap (q : Nat) (u : Word) : Cap (menuJ q u) := by
  unfold menuJ
  apply bind_cap _ (fun _ _ => free_cap _)
  apply bind_cap (free_cap _)
  intro n v
  apply collect_cap
  intro r
  exact bind_cap (free_cap _) (collect_cap (idx_cap q) false)

theorem row_cap (k p q : Nat) (u : Word) : Cap (rowJ k p q u) := by
  unfold rowJ
  apply bind_cap _ (fun _ _ => free_cap _)
  apply bind_cap (show Cap (label p u) from Nat.zero_le _)
  exact fun _ v => bind_cap (pack_cap (menu_cap q) k v) fun _ _ => free_cap _

theorem frame_cap (u : Word) : Cap (frameJ u) := by
  unfold frameJ
  apply bind_cap (free_cap _)
  intro k a
  apply bind_cap (free_cap _)
  intro p b
  apply bind_cap (free_cap _)
  intro q c
  apply bind_cap (idx_cap _ _)
  intro s v
  exact bind_cap (pack_cap (row_cap k.val p.val q.val) _ _) fun _ _ => free_cap _

theorem token_cap (k p : Nat) (u : Word) : Cap (tokenJ k p u) := by
  unfold tokenJ
  split
  · rename_i v
    exact Nat.le_trans (idx_cap p v) (Nat.le_add_right _ 3)
  · exact free_cap _

theorem tree_cap (k p t m : Nat) (u : Word) : Cap (tree k p t m u) := by
  induction t generalizing m u with
  | zero => cases m <;> exact free_cap _
  | succ t ih =>
    cases m with
    | zero => exact free_cap _
    | succ m =>
      rw [tree]
      exact bind_cap (token_cap k p u) fun a v => ih (m+a) v

theorem cells_bound (u : Word) :
    (executeJ u).work.indexCells ≤ (executeJ u).report.bits := by
  unfold executeJ
  dsimp only
  split
  · exact frame_cap _
  · rename_i g r _
    have cq : Cap (queryJ g r) := tree_cap ..
    exact Nat.add_le_add (frame_cap u) cq

theorem cells_input (u : Word) : (executeJ u).work.indexCells ≤ u.length := by
  have h := cells_bound u
  rw [Local.erase] at h
  exact Nat.le_trans h (bits_range u).2

end ATL.Encoding.Listed.Wire.Pull.Arithmetic
