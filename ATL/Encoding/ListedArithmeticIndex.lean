import ATL.Encoding.ListedRangeCheck

namespace ATL.Encoding.Listed.Wire.Pull.Arithmetic
open ATL.Complexity.IndexOrder


/-- The length proof comes from the successful cut. The only range
decision is the digit comparison and a test for an empty domain. -/
def finishCopy (q : Nat) (u : Word) (len : u.length = indexWidth q) : Option (Fin q) :=
  let x := accumulate u
  if h : (check q x).1 = true ∧ q ≠ 0 then
    some ⟨x.number,by
      have le := (check_ok q u len).mp h.1
      have pos := h.2
      simp only [x,representation]
      omega⟩
  else none

theorem finish_some (q : Nat) (u : Word) (len : u.length = indexWidth q) (i : Fin q) :
    finishCopy q u len = some i ↔ u = putIndex i [] := by
  simp only [finishCopy]
  split
  · rename_i h
    rw [Option.some.injEq,Fin.ext_iff]
    simp only [representation]
    constructor
    · intro e
      exact ATL.Complexity.IndexOrder.unique _ _ (by simp [len,putIndex_length]) (e.trans (index i).symm)
    · intro e; rw [e,index]
  · rename_i h
    constructor
    · intro e; contradiction
    · intro e
      have le : value u ≤ q-1 := by rw [e,index]; omega
      exact (h ⟨(check_ok q u len).mpr le,Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)⟩).elim

theorem finish_reject (q : Nat) (u : Word) (len : u.length = indexWidth q) :
    finishCopy q u len = none ↔ q ≤ value u := by
  simp only [finishCopy]
  split
  · rename_i h
    have := (check_ok q u len).mp h.1
    have := h.2
    simp; omega
  · rename_i h
    simp only [check_ok q u len] at h
    simp; omega

theorem cut_size (n : Nat) (w u r : Word) (h : (cut n w).out.1 = some (u,r)) :
    u.length = n := by
  rw [cut_spec] at h
  split at h
  · rename_i le; cases h; simp [Nat.min_eq_left le]
  · contradiction

def read (q : Nat) (w : Word) : Option (Fin q × Word) :=
  match h : (cut (indexWidth q) w).out.1 with
  | none => none
  | some (u,r) => (finishCopy q u (cut_size _ _ _ _ h)).map fun i => (i,r)

theorem read_eq (q : Nat) (w : Word) : read q w = readIndex q w := by
  apply Option.ext
  rintro ⟨i,r⟩
  rw [readIndex_iff]
  unfold read
  split
  · rename_i h
    rw [cut_spec] at h
    simp only [reduceCtorEq,false_iff]
    intro e
    simp [e,putIndex_length] at h
  · rename_i u v h
    have len := cut_size _ _ _ _ h
    have e : w = u ++ v := by
      rw [cut_spec] at h
      split at h
      · cases h; simp
      · contradiction
    simp only [Option.map_eq_some_iff,finish_some,Prod.mk.injEq]
    constructor
    · rintro ⟨a,ha,rfl,rfl⟩
      rw [e,ha,← putIndex_append,List.nil_append]
    · intro ok
      rw [ok] at e
      have z : putIndex i [] ++ r = u ++ v := by rw [← putIndex_append,List.nil_append,e]
      have l : (putIndex i []).length = u.length := by simp [len,putIndex_length]
      have h₁ := congrArg (List.take u.length) z
      have h₂ := congrArg (List.drop u.length) z
      rw [List.take_left,← l,List.take_left] at h₁
      rw [List.drop_left,← l,List.drop_left] at h₂
      exact ⟨i,h₁.symm,rfl,h₂.symm⟩

theorem short (q : Nat) (w : Word) (h : w.length < indexWidth q) : read q w = none := by
  unfold read
  split
  · rfl
  · rename_i e; simp [cut_spec,Nat.not_le.mpr h] at e

theorem one_state (r : Word) :
    read 1 (false :: r) = some (0,r) ∧ read 1 (true :: r) = none := by
  rw [read_eq,read_eq]
  exact ⟨rfl,rfl⟩

end ATL.Encoding.Listed.Wire.Pull.Arithmetic
