import ATL.Encoding.MenuScan

/-! A row validator that never constructs a profile or successor table. -/
namespace ATL.Encoding.RowScan
open Block Skip

def mask (p : Nat) : Reader := fun w =>
  if p ≤ w.length then some (w.drop p) else none

theorem mask_iff (p : Nat) (w r : Word) :
    mask p w = some r ↔ ∃ v : Vector Bool p, w = v.toList ++ r := by
  constructor
  · intro h
    rw [mask] at h
    split at h
    · rename_i le
      cases h
      exact ⟨⟨(w.take p).toArray,by simp [Nat.min_eq_left le]⟩,by simp⟩
    · contradiction
  · rintro ⟨v,rfl⟩
    simp [mask]

def successors (q n : Nat) : Reader := fun u =>
  if n ≤ u.length / indexWidth q then many (dropValue (index q)) n u else none

theorem successors_iff {k : Nat} (q : Nat) (d : Menus k) (u r : Word) :
    successors q (entries d) u = some r ↔ ∃ f, u = (tableBlock q d).bits f ++ r := by
  rw [successors]
  split
  · exact table q d u r
  · rename_i bad
    constructor
    · simp
    · rintro ⟨f,rfl⟩
      rw [Nat.le_div_iff_mul_le (indexWidth_pos q),List.length_append,tableBlock_length] at bad
      exact False.elim (bad (Nat.le_add_right ..))

def row (k p q : Nat) : Reader := fun w => do
  let t ← mask p w
  let (n,u) ← MenuScan.scan k (t.length / indexWidth q) t
  successors q n u

theorem exact_row (k p q : Nat) : Exact (row k p q) (rowBlock k p q) := by
  intro w r
  simp only [row,bind,Option.bind_eq_some_iff]
  constructor
  · rintro ⟨t,h,⟨n,u⟩,hn,hs⟩
    obtain ⟨v,rfl⟩ := (mask_iff ..).mp h
    obtain ⟨d,rfl,rfl,_⟩ := MenuScan.sound hn
    obtain ⟨f,rfl⟩ := (successors_iff q d u r).mp hs
    exact ⟨⟨v,d,f⟩,by simp [rowBlock,GameRow.bits]⟩
  · rintro ⟨⟨v,d,f⟩,rfl⟩
    let u := (tableBlock q d).bits f ++ r
    let t := (positive.seq k).bits d ++ u
    have le : entries d ≤ t.length / indexWidth q := by
      rw [Nat.le_div_iff_mul_le (indexWidth_pos q)]
      unfold t u
      rw [List.length_append,List.length_append,tableBlock_length]
      omega
    exact ⟨t,(mask_iff ..).mpr ⟨v,by simp [rowBlock,GameRow.bits,t,u]⟩,
      (entries d,u),MenuScan.complete d le u,(successors_iff q d u r).mpr ⟨f,rfl⟩⟩

theorem rows (k p q : Nat) :
    Exact (many (row k p q) q) ((rowBlock k p q).seq q) :=
  Skip.seq (exact_row k p q) q

end ATL.Encoding.RowScan
