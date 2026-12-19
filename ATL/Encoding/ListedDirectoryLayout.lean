import ATL.Encoding.ListedArrayWriter

namespace ATL.Encoding.Listed.Wire.Pull.Directory

variable {α β : Type} {q k : Nat}

/-- Menu blocks first, each of width k. The final q entries hold a
state payload and the base address of the corresponding block. -/
inductive Cell (α β : Type) where
  | menu (data : β)
  | state (data : α) (base : Nat)
  deriving Repr, DecidableEq

def blocks (f : Fin q → Fin k → β) : List (Cell α β) :=
  (List.ofFn fun i => List.ofFn fun j => Cell.menu (f i j)).flatten

theorem block_size (f : Fin q → Fin k → β) :
    (blocks (α := α) f).length = q*k := by
  induction q with
  | zero => simp [blocks]
  | succ q ih =>
    unfold blocks
    rw [List.ofFn_succ,List.flatten_cons,List.length_append,List.length_ofFn]
    exact (Nat.add_comm ..).trans (by rw [Nat.succ_mul,← ih (fun i => f i.succ)]; rfl)

theorem block_read (f : Fin q → Fin k → β) (i : Fin q) (j : Fin k) :
    (blocks (α := α) f)[i.val*k+j.val]? = some (.menu (f i j)) := by
  induction q with
  | zero => exact Fin.elim0 i
  | succ q ih =>
    unfold blocks
    rw [List.ofFn_succ,List.flatten_cons]
    cases i using Fin.cases with
    | zero =>
      simp only [Fin.val_zero,Nat.zero_mul,Nat.zero_add]
      rw [List.getElem?_append_left (by simp)]
      simp [j.isLt]
    | succ i =>
      rw [Fin.val_succ,Nat.succ_mul,List.getElem?_append_right (by simp; omega),
        List.length_ofFn,show i.val*k+k+j.val-k = i.val*k+j.val by omega]
      exact ih (fun a => f a.succ) i

def stamp (k : Nat) : Nat → List α → List (Cell α β)
  | _, [] => []
  | b, x :: xs => .state x b :: stamp k (b+k) xs

theorem stamp_size (b : Nat) (xs : List α) :
    (stamp (β := β) k b xs).length = xs.length := by
  induction xs generalizing b <;> simp [stamp, *]

theorem stamp_read (b : Nat) (f : Fin q → α) (i : Fin q) :
    (stamp (β := β) k b (List.ofFn f))[i.val]? =
      some (.state (f i) (b+i.val*k)) := by
  induction q generalizing b with
  | zero => exact Fin.elim0 i
  | succ q ih =>
    rw [List.ofFn_succ,stamp]
    cases i using Fin.cases with
    | zero => simp
    | succ i =>
      rw [Fin.val_succ,List.getElem?_cons_succ,ih,Nat.succ_mul]
      simp only [Nat.add_assoc,Nat.add_comm k]

theorem block_lt (i : Fin q) (j : Fin k) : i.val*k+j.val < q*k := by
  have h := Nat.mul_le_mul_right k i.isLt
  rw [Nat.succ_mul] at h
  omega

theorem no_alias (i a : Fin q) (j b : Fin k)
    (e : i.val*k+j.val = a.val*k+b.val) : i = a ∧ j = b := by
  have d (r : Fin q) (s : Fin k) : (r.val*k+s.val)/k = r.val :=
    Nat.div_eq_of_lt_le (by omega) (by rw [Nat.succ_mul]; omega)
  have h : i = a := Fin.ext (by rw [← d i j,e,d])
  subst a
  exact ⟨rfl,Fin.ext (by omega)⟩

end ATL.Encoding.Listed.Wire.Pull.Directory
