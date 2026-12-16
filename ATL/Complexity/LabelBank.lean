import ATL.Complexity.TreeMeasured

/-! A supplied row-major label bank. Validity constrains the live
rectangle only. The inverse map is useful for constructing fixtures. -/
namespace ATL.Complexity.LabelBank
open IndexMemory
variable {q p : Nat}

def addr (p i a : Nat) := i*p+a

def Holds (labels : Vector (Vector Bool p) q) (b : Bank) :=
  ∀ (i : Fin q) (a : Fin p), b (addr p i.val a.val) = labels[i.val][a.val].toNat

theorem range (i : Fin q) (a : Fin p) : addr p i.val a.val < q*p := by
  have h := Nat.mul_le_mul_right p i.isLt
  rw [Nat.succ_mul] at h
  unfold addr
  omega

theorem inverse (i : Nat) (a : Fin p) :
    addr p i a.val / p = i ∧ addr p i a.val % p = a.val := by
  have pos : 0 < p := by have := a.isLt; omega
  rw [addr,Nat.add_comm,Nat.add_mul_div_right _ _ pos,Nat.div_eq_of_lt a.isLt,
    Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt a.isLt,Nat.zero_add]
  exact ⟨rfl,rfl⟩

theorem injective (i j : Nat) (a b : Fin p)
    (e : addr p i a.val = addr p j b.val) : i = j ∧ a = b := by
  have h := inverse i a
  rw [e,(inverse j b).1,(inverse j b).2] at h
  exact ⟨h.1.symm,Fin.ext h.2.symm⟩

def view (labels : Vector (Vector Bool p) q) (old : Bank) : Bank := fun j =>
  if h : j / p < q then
    if e : j % p < p then labels[j/p][j%p].toNat else old j
  else old j

theorem viewed (labels : Vector (Vector Bool p) q) (old : Bank) :
    Holds labels (view labels old) := by
  intro i a
  simp [view,(inverse i.val a).1,(inverse i.val a).2,i.isLt,a.isLt]

theorem outside (labels : Vector (Vector Bool p) q) (old : Bank) (j : Nat) (h : q*p ≤ j) :
    view labels old j = old j := by
  by_cases z : p = 0
  · subst p; simp [view]
  · have l := (Nat.le_div_iff_mul_le (by omega : 0 < p)).mpr h
    simp [view,Nat.not_lt_of_le l]

end ATL.Complexity.LabelBank
