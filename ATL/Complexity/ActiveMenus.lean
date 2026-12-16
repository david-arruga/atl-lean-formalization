import ATL.Complexity.DenseEdges

/-! Drop forced players once, before consulting any coalition. Retain
absolute mask addresses so later compilation never scans the omitted run. -/
namespace ATL.Complexity.ActiveMenus
open Encoding

structure Entry where
  player : Nat
  radix : Nat
  active : 2 ≤ radix

def directory : {k : Nat} → Menus k → Nat → List Entry
  | 0, _, _ => []
  | _+1, d, b =>
    let t := directory (tailMenus d) (b+1)
    if h : 2 ≤ (d 0).val then ⟨b,(d 0).val,h⟩ :: t else t

def volume (xs : List Entry) := (xs.map Entry.radix).prod

theorem positive (xs : List Entry) : 0 < volume xs := by
  induction xs with
  | nil => exact Nat.zero_lt_one
  | cons x xs ih => exact Nat.mul_pos (Nat.lt_of_lt_of_le (by decide : 0 < 2) x.active) ih

theorem sparse (xs : List Entry) : 2^xs.length ≤ volume xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    rw [List.length_cons,Nat.pow_succ,Nat.mul_comm]
    exact Nat.mul_le_mul x.active ih

theorem size (xs : List Entry) : xs.length+1 ≤ volume xs :=
  Nat.le_trans (Nat.lt_two_pow_self) (sparse xs)

variable {k : Nat} (d : Menus k) (b : Nat)
theorem entries_eq : volume (directory d b) = entries d := by
  induction k generalizing b with
  | zero => rfl
  | succ k ih =>
    rw [directory,entries]
    split
    · change (d 0).val * volume (directory (tailMenus d) (b+1)) = _
      rw [ih,Nat.mul_comm]
    · have h := (d 0).property
      rw [ih,show (d 0).val = 1 by omega,Nat.mul_one]

theorem address (e : Entry) (h : e ∈ directory d b) :
    b ≤ e.player ∧ e.player < b+k ∧ e.radix ≤ entries d := by
  induction k generalizing b with
  | zero => contradiction
  | succ k ih =>
    have u := entries_pos (tailMenus d)
    have v := (d 0).property
    rw [entries]
    have f := Nat.le_mul_of_pos_right (entries (tailMenus d)) v
    have g := Nat.le_mul_of_pos_left (d 0).val u
    rw [directory] at h
    split at h
    · rcases List.mem_cons.mp h with rfl | m
      · simp; omega
      · have := ih _ (b+1) m; omega
    · have := ih _ (b+1) h; omega

end ATL.Complexity.ActiveMenus
