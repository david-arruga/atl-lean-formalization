import ATL.Encoding.ListedDirectoryFailure

namespace ATL.Encoding.Listed.Wire.Pull.Directory

open Arithmetic

/-- Audit the address increments of a sequential writer. The final
one-past address must fit as well, even at powers of two. -/
def advances (size step : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, base => (addr (bits size) base step).2.2 + advances size step n (base+step)

theorem advance_cost (size step n base : Nat) (cap : base+n*step ≤ size) :
    advances size step n base = n * bits size := by
  induction n generalizing base with
  | zero => simp [advances]
  | succ n ih =>
    rw [Nat.succ_mul] at cap
    rw [advances,safe _ _ _ (by omega),ih _ (by omega),Nat.succ_mul]
    exact Nat.add_comm ..

def construction (q k : Nat) :=
  let size := q*(k+1)
  advances size 1 size 0 + advances size k q 0

theorem construction_eq (q k : Nat) :
    construction q k = (q*(k+1)+q)*bits (q*(k+1)) := by
  simp only [construction]
  rw [advance_cost _ _ _ _ (by simp),advance_cost _ _ _ _ (by simp [Nat.mul_add]),Nat.add_mul]

theorem construction_bound (q k B : Nat) (cap : q*(k+1) ≤ B) :
    construction q k ≤ 2*(q*(k+1))*bits B := by
  have h : bits (q*(k+1)) ≤ bits B := (indexWidth_le_iff ..).mpr
    ⟨indexWidth_pos _,Nat.le_trans (Nat.succ_le_succ cap) (indexWidth_fits _)⟩
  rw [construction_eq]
  exact Nat.mul_le_mul (by rw [Nat.mul_add,Nat.mul_one]; omega) h

variable {α β : Type} {q k : Nat}

def bill (m : Image α β) (requests : List (Nat × Nat)) :=
  (requests.map fun r => (access m r.1 r.2).2.1 + (access m r.1 r.2).2.2).sum

theorem bill_bound (g : Fin q → α) (f : Fin q → Fin k → β) (requests : List (Nat × Nat)) :
    bill (layout g f) requests ≤ requests.length * (2*bits (q*(k+1))+2) := by
  unfold bill
  induction requests with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨i,j⟩ := a
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    dsimp only
    by_cases h : q ≤ i ∨ k ≤ j
    · rw [access_bad _ _ _ _ h]
      simp only
      omega
    · have a : i < q := by omega
      have b : j < k := by omega
      rw [access_ok g f ⟨i,a⟩ ⟨j,b⟩]
      simp only
      omega

/-- Reserve advances for nested arrays and, when syntax succeeds,
a second copy into the image plus the offsets stored with state entries.
The receipt already includes the nested writes. -/
def constructionReserve (w : Word) :=
  let r := (executeFlat w).1.report
  let d := bits w.length
  r.slots*d + if r.result = .malformed then 0 else r.slots + 2*r.slots*d

theorem slots_input (w : Word) : (executeFlat w).1.report.slots ≤ w.length := by
  rw [execute_eq,Header.receipt_eq,Local.erase]
  exact Nat.le_trans (tight_slots _) (bits_range _).2

theorem reserve_bound (w : Word) :
    constructionReserve w ≤ w.length*(3*bits w.length+1) := by
  have h := slots_input w
  have hh := Nat.mul_le_mul_right (bits w.length) h
  simp only [constructionReserve,Nat.mul_add,Nat.mul_one,Nat.mul_assoc]
  rw [Nat.mul_left_comm w.length 3]
  split <;> omega

theorem reserve_failure (w : Word) (bad : decode w = none) :
    constructionReserve w = (compile w).slots * bits w.length := by
  have h := (malformed_iff w).mpr bad
  simp only [constructionReserve,execute_eq,Header.receipt_eq,Local.erase,Pull.result_eq,h]
  simp

end ATL.Encoding.Listed.Wire.Pull.Directory
