import ATL.Encoding.ListedDirectoryLayout

namespace ATL.Encoding.Listed.Wire.Pull.Directory

variable {α β : Type} {q k : Nat}

structure Image (α β : Type) where
  store : Writer (Cell α β)
  base : Nat
  stride : Nat

def layout (g : Fin q → α) (f : Fin q → Fin k → β) : Image α β :=
  let lower := build (q*(k+1)) (blocks f)
  let upper := write lower (stamp k 0 (List.ofFn g))
  ⟨upper,lower.data.size,k⟩

theorem lower_size (f : Fin q → Fin k → β) (n : Nat) :
    (build n (blocks (α := α) f)).data.size = q*k := by
  simp [array_eq,block_size]

theorem base_eq (g : Fin q → α) (f : Fin q → Fin k → β) :
    (layout g f).base = q*k := lower_size f _

theorem size_eq (g : Fin q → α) (f : Fin q → Fin k → β) :
    (layout g f).store.data.size = q*(k+1) := by
  rw [← Array.length_toList]
  simp only [layout,(write_spec ..).1,List.length_append,stamp_size,List.length_ofFn,
    Array.length_toList,lower_size,Nat.mul_add,Nat.mul_one]

theorem costs (g : Fin q → α) (f : Fin q → Fin k → β) :
    (layout g f).store.writes = q*(k+1) ∧ (layout g f).store.advances = q*(k+1) := by
  simp only [layout,(write_spec ..).2.1,(write_spec ..).2.2,(counts ..).1,(counts ..).2,
    stamp_size,List.length_ofFn,block_size,Nat.mul_add,Nat.mul_one]
  trivial

theorem menu_read (g : Fin q → α) (f : Fin q → Fin k → β) (i : Fin q) (j : Fin k) :
    (layout g f).store.data[i.val*k+j.val]? = some (.menu (f i j)) := by
  unfold layout
  dsimp only
  rw [old_cell _ _ _ (by rw [lower_size]; exact block_lt i j),array_eq]
  simpa using block_read (α := α) f i j

theorem state_read (g : Fin q → α) (f : Fin q → Fin k → β) (i : Fin q) :
    (layout g f).store.data[(layout g f).base+i.val]? =
      some (.state (g i) (i.val*k)) := by
  unfold layout
  dsimp only
  rw [new_cell,stamp_read,Nat.zero_add]

/-- The state address already lies beyond the array for i ≥ q.
The local column check prevents crossing into a different menu block. -/
def fetch (m : Image α β) (i j : Nat) : Option (α × β) := do
  if j ≥ m.stride then none else
    let .state x b ← m.store.data[m.base+i]? | none
    let .menu y ← m.store.data[b+j]? | none
    some (x,y)

theorem fetch_ok (g : Fin q → α) (f : Fin q → Fin k → β) (i : Fin q) (j : Fin k) :
    fetch (layout g f) i.val j.val = some (g i,f i j) := by
  have h : ¬ j.val ≥ (layout g f).stride := Nat.not_le.mpr j.isLt
  simp [fetch,h,state_read,menu_read]

theorem past_state (g : Fin q → α) (f : Fin q → Fin k → β) (i j : Nat) (h : q ≤ i) :
    fetch (layout g f) i j = none := by
  have bound : (layout g f).store.data.size ≤ (layout g f).base+i := by
    rw [size_eq,base_eq,Nat.mul_add,Nat.mul_one]; omega
  unfold fetch
  split
  · rfl
  · rw [Array.getElem?_eq_none bound]; rfl

theorem past_menu (g : Fin q → α) (f : Fin q → Fin k → β) (i j : Nat) (h : k ≤ j) :
    fetch (layout g f) i j = none := by
  unfold fetch
  rw [if_pos (show j ≥ (layout g f).stride from h)]

theorem fetch_none (g : Fin q → α) (f : Fin q → Fin k → β) (i j : Nat) :
    fetch (layout g f) i j = none ↔ q ≤ i ∨ k ≤ j := by
  constructor
  · intro h
    by_cases a : i < q
    · by_cases b : j < k
      · rw [fetch_ok g f ⟨i,a⟩ ⟨j,b⟩] at h; contradiction
      · exact Or.inr (by omega)
    · exact Or.inl (by omega)
  · rintro (a|b)
    · exact past_state g f i j a
    · exact past_menu g f i j b

end ATL.Encoding.Listed.Wire.Pull.Directory
