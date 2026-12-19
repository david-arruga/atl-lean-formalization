import ATL.Encoding.ListedFields

namespace ATL.Encoding.Listed.Wire.Pull.Directory

variable {α : Type}

/-- Append at the current end. Both counters are cumulative, including
the address advance after the last write. -/
structure Writer (α : Type) where
  data : Array α
  writes : Nat := 0
  advances : Nat := 0

def emit (a : Writer α) (x : α) : Writer α :=
  ⟨a.data.push x,a.writes+1,a.advances+1⟩

def write (a : Writer α) (xs : List α) := xs.foldl emit a

theorem write_spec (xs : List α) (a : Writer α) :
    (write a xs).data.toList = a.data.toList ++ xs ∧
    (write a xs).writes = a.writes + xs.length ∧
    (write a xs).advances = a.advances + xs.length := by
  induction xs generalizing a with
  | nil => simp [write]
  | cons x xs ih =>
    change (write (emit a x) xs).data.toList = _ ∧
      (write (emit a x) xs).writes = _ ∧ (write (emit a x) xs).advances = _
    obtain ⟨e,h,k⟩ := ih (emit a x)
    rw [e,h,k]
    simp [emit]; omega

theorem old_cell (xs : List α) (a : Writer α) (i : Nat) (h : i < a.data.size) :
    (write a xs).data[i]? = a.data[i]? := by
  rw [← Array.getElem?_toList,(write_spec ..).1,List.getElem?_append_left (by simpa using h),
    Array.getElem?_toList]

theorem new_cell (xs : List α) (a : Writer α) (i : Nat) :
    (write a xs).data[a.data.size+i]? = xs[i]? := by
  rw [← Array.getElem?_toList,(write_spec ..).1,List.getElem?_append_right (by simp)]
  simp

def build (n : Nat) (xs : List α) := write ⟨Array.emptyWithCapacity n,0,0⟩ xs

theorem array_eq (n : Nat) (xs : List α) : (build n xs).data = xs.toArray := by
  apply Array.toList_inj.mp
  simp [build,(write_spec ..).1]

theorem counts (n : Nat) (xs : List α) :
    (build n xs).writes = xs.length ∧ (build n xs).advances = xs.length := by
  simp [build,(write_spec ..).2.1,(write_spec ..).2.2]

def indexed {n : Nat} (xs : List α) (h : xs.length = n) : Fin n → α :=
  let v : Vector α n := ⟨(build n xs).data,by simp [array_eq,h]⟩
  fun i => v[i.val]

theorem indexed_eq {n : Nat} (xs : List α) (h : xs.length = n) :
    indexed xs h = Field.pack xs h := by
  simp only [indexed,array_eq,Field.pack]

theorem lookup {n : Nat} (xs : List α) (h : xs.length = n) (i : Fin n) :
    (build n xs).data[i.val]? = some (Field.pack xs h i) := by
  rw [array_eq]
  simp [Field.pack,Vector.getElem_mk,List.getElem?_eq_getElem (show i.val < xs.length by omega)]

end ATL.Encoding.Listed.Wire.Pull.Directory
