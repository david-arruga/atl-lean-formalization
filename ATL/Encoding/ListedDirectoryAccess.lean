import ATL.Encoding.ListedAddressAdder

namespace ATL.Encoding.Listed.Wire.Pull.Directory

open Arithmetic

variable {α β : Type} {q k : Nat}

def probe (m : Image α β) (base offset : Nat) : Option (Cell α β) × Nat :=
  let d := addr (bits m.store.data.size) base offset
  (if d.2.1 then none else m.store.data[number d.1]?,d.2.2)

theorem probe_eq (m : Image α β) (base offset : Nat)
    (h : base+offset ≤ m.store.data.size) :
    probe m base offset = (m.store.data[base+offset]?,bits m.store.data.size) := by
  have e : number (prepare (bits m.store.data.size) (base+offset)) = base+offset :=
    prepare_value _ _ (Nat.lt_of_le_of_lt h (fits_end _))
  simp [probe,safe _ _ _ h,e]

/-- Check both dimensions before narrowing any untrusted natural index.
The second component counts adder columns, the third array probes. -/
def access (m : Image α β) (i j : Nat) : Option (α × β) × Nat × Nat :=
  if i ≥ m.store.data.size - m.base ∨ j ≥ m.stride then (none,0,0)
  else
    let a := probe m m.base i
    match a.1 with
    | some (.state x b) =>
      let r := probe m b j
      match r.1 with
      | some (.menu y) => (some (x,y),a.2+r.2,2)
      | _ => (none,a.2+r.2,2)
    | _ => (none,a.2,1)

theorem height (g : Fin q → α) (f : Fin q → Fin k → β) :
    (layout g f).store.data.size - (layout g f).base = q := by
  rw [size_eq,base_eq,Nat.mul_add,Nat.mul_one]; omega

theorem access_ok (g : Fin q → α) (f : Fin q → Fin k → β) (i : Fin q) (j : Fin k) :
    access (layout g f) i.val j.val =
      (some (g i,f i j),2*bits (q*(k+1)),2) := by
  have a : (layout g f).base+i.val ≤ (layout g f).store.data.size := by
    rw [size_eq,base_eq,Nat.mul_add,Nat.mul_one]; omega
  have b : i.val*k+j.val ≤ (layout g f).store.data.size := by
    have := block_lt i j
    rw [size_eq,Nat.mul_add]; omega
  have ok : ¬ (i.val ≥ (layout g f).store.data.size - (layout g f).base ∨
      j.val ≥ (layout g f).stride) := by
    rw [height]
    exact not_or_intro (Nat.not_le.mpr i.isLt) (Nat.not_le.mpr j.isLt)
  simp only [access,if_neg ok,probe_eq _ _ _ a,state_read,probe_eq _ _ _ b,menu_read]
  rw [size_eq,Nat.two_mul]

theorem access_bad (g : Fin q → α) (f : Fin q → Fin k → β) (i j : Nat)
    (h : q ≤ i ∨ k ≤ j) :
    access (layout g f) i j = (none,0,0) := by
  rw [access,height,if_pos (show i ≥ q ∨ j ≥ (layout g f).stride from h)]

theorem access_agrees (g : Fin q → α) (f : Fin q → Fin k → β) (i j : Nat) :
    (access (layout g f) i j).1 = fetch (layout g f) i j := by
  by_cases h : q ≤ i ∨ k ≤ j
  · rw [access_bad _ _ _ _ h,(fetch_none ..).mpr h]
  · have a : i < q := by omega
    have b : j < k := by omega
    exact (congrArg Prod.fst (access_ok g f ⟨i,a⟩ ⟨j,b⟩)).trans
      (fetch_ok g f ⟨i,a⟩ ⟨j,b⟩).symm

end ATL.Encoding.Listed.Wire.Pull.Directory
