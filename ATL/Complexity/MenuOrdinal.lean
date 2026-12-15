import ATL.Complexity.MenuSweep

/-! No product is needed by the transition. These two numbers
interpret the marked cells for the correctness proof only. -/
namespace ATL.Complexity.MenuOrdinal
open Encoding MenuSweep

def total : Digits → Nat
  | [] => 1
  | (i,a) :: ds => total ds * (i+a+1)

def value : Digits → Nat
  | [] => 0
  | (i,a) :: ds => value ds * (i+a+1) + i

theorem reset_spec (ds : Digits) :
    reset (reset ds) = reset ds ∧ total (reset ds) = total ds ∧
    value (reset ds) = 0 ∧ (marks (reset ds)).length = (marks ds).length := by
  induction ds with
  | nil => exact ⟨rfl,rfl,rfl,rfl⟩
  | cons d ds ih =>
    obtain ⟨i,a⟩ := d
    simp [reset,total,value,marks,size,ih.1,ih.2.1,ih.2.2.1,ih.2.2.2]

theorem below (ds : Digits) : value ds < total ds := by
  induction ds with
  | nil => exact Nat.zero_lt_one
  | cons d ds ih =>
    obtain ⟨i,a⟩ := d
    have le := Nat.mul_le_mul_right (i+a+1) ih
    rw [Nat.succ_mul] at le
    rw [value,total]
    omega

theorem advance (ds : Digits) :
    match inc ds with
    | none => value ds + 1 = total ds
    | some es => reset es = reset ds ∧ value es = value ds + 1 := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    obtain ⟨i,_ | a⟩ := d
    · rw [inc]
      cases h : inc ds with
      | none =>
        rw [h] at ih
        have eq : value ds + 1 = total ds := ih
        simp [value,total,← eq,Nat.add_mul,Nat.add_assoc]
      | some es =>
        rw [h] at ih
        obtain ⟨r,v⟩ : reset es = reset ds ∧ value es = value ds + 1 := ih
        simp [reset,value,r,v,Nat.add_mul,Nat.add_assoc]
    · simp [inc,reset,value,Nat.add_right_comm i 1 a,Nat.add_assoc]

theorem stable (ds : Digits) :
    reset (result ds) = reset ds ∧ (marks (result ds)).length = (marks ds).length := by
  have h : reset (result ds) = reset ds := by
    have a := advance ds
    unfold result
    cases e : inc ds with
    | none => exact (reset_spec ds).1
    | some es =>
      rw [e] at a
      exact a.1
  exact ⟨h,by rw [← (reset_spec (result ds)).2.2.2,h,(reset_spec ds).2.2.2]⟩

end ATL.Complexity.MenuOrdinal
