import ATL.Complexity.DenseSetup

/-! A fresh row per instruction prevents destructive writes to a
still-live guard. Use a stack of row numbers and one flat bit bank. -/
namespace ATL.Complexity.RegionBank
open WordPath IndexMemory

structure Mem where
  top : Nat
  ids : Bank
  bits : Bank

variable {q : Nat}
def get (m : Mem) (j : Nat) (i : Fin q) := m.bits (m.ids j*q+i.val) == 1

structure Reg where
  pos : Nat
  bits : Bank

def copy (r : Nat) (f : Fin q → Bool) : Machine Reg where
  tick z :=
    if h : z.pos < q then
      ⟨z.pos+1,put z.bits (r*q+z.pos) (f ⟨z.pos,h⟩).toNat⟩
    else z
  legal B z := z.pos < q ∧ q ≤ B ∧ r ≤ B ∧ r*q+z.pos < B
  halt z := z.pos == q

def collect (r : Nat) (f : Fin q → Bool) (a : Bank) : Reg :=
  execute (copy r f) q ⟨0,a⟩

abbrev write (r : Nat) (f : Fin q → Bool) (a : Bank) := (collect r f a).bits

theorem path (r : Nat) (f : Fin q → Bool) (a : Bank) (N : Nat) (h : r < N) :
    let b := write r f a
    Path (copy r f) (N*q+N) ⟨0,a⟩ q ⟨q,b⟩ ∧
    (∀ i : Fin q, b (r*q+i.val) = (f i).toNat) ∧
    ∀ j, j < r*q ∨ (r+1)*q ≤ j → b j = a j := by
  have cap := Nat.mul_le_mul_right q h
  change (r+1)*q ≤ N*q at cap
  rw [Nat.succ_mul] at cap
  have go (n : Nat) (l : n ≤ q) :
      ∃ b, Path (copy r f) (N*q+N) ⟨0,a⟩ n ⟨n,b⟩ ∧
      (∀ i : Fin q, i.val < n → b (r*q+i.val) = (f i).toNat) ∧
      ∀ j, j < r*q ∨ r*q+n ≤ j → b j = a j := by
    induction n with
    | zero => exact ⟨a,.refl _,by simp,fun _ _ => rfl⟩
    | succ n ih =>
      obtain ⟨b,p,e,o⟩ := ih (by omega)
      refine ⟨put b (r*q+n) (f ⟨n,l⟩).toNat,join p (.step ?_ ?_ ?_),?_,?_⟩
      · simp [copy,show n ≠ q by omega]
      · exact ⟨l,by omega,by omega,by dsimp; omega⟩
      · simp only [copy,dif_pos (show n < q from l)]
        exact .refl _
      · intro i hi
        by_cases eq : i.val = n
        · rw [show i = ⟨n,l⟩ from Fin.ext eq]; simp [put]
        · rw [put,if_neg (by omega)]; exact e _ (by omega)
      · intro j hj
        rw [put,if_neg (by omega)]; exact o j (by omega)
  obtain ⟨b,p,e,o⟩ := go q (Nat.le_refl _)
  have w : write r f a = b := by rw [write,collect,stops p (by simp [copy]) (Nat.le_refl _)]
  rw [w]
  exact ⟨p,fun i => e i i.isLt,by rw [Nat.succ_mul]; exact o⟩

end ATL.Complexity.RegionBank
