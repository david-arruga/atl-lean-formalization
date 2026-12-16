import ATL.Complexity.RankOrder

/-! A sparse row produces exactly the sequence of proposal ranks for
its successor array. Count every visited prefix, including all leaves. -/
namespace ATL.Complexity.ProposalStream
open Encoding ActiveMenus RankStream ProposalRank

variable {k : Nat} (d : Menus k) (a : Fin k → Bool)
def mask (i : Nat) := if h : i < k then a ⟨i,h⟩ else false

def run (xs : List Entry) := emit (mask a) xs 0 ⟨[],0,0⟩

def width (m : Nat → Bool) : List Entry → Nat
  | [] => 1
  | x :: xs => (if m x.player then x.radix else 1) * width m xs

theorem widthBound (m : Nat → Bool) (xs : List Entry) :
    0 < width m xs ∧ width m xs ≤ volume xs := by
  induction xs with
  | nil => exact ⟨Nat.zero_lt_one,Nat.le_refl _⟩
  | cons x xs ih =>
    rw [width]
    have := x.active
    exact ⟨Nat.mul_pos (by split <;> omega) ih.1,Nat.mul_le_mul (by split <;> omega) ih.2⟩

theorem blocks (m : Nat → Bool) (b : Nat) :
    width m (directory d b) = count d (RankOrder.slice m b) := by
  unfold count
  induction k generalizing b with
  | zero => rfl
  | succ k ih =>
    rw [entries,Nat.mul_comm,directory]
    have f := ih (tailMenus d) (b+1)
    rw [← RankOrder.shift] at f
    change width m (directory (tailMenus d) (b+1)) =
      entries (tailMenus (radix d (RankOrder.slice m b))) at f
    rw [← f]
    split
    · by_cases hm : m b = true <;> simp [width,radix,RankOrder.slice,hm]
    · have h := (d 0).property
      have one : (d 0).val = 1 := by omega
      simp only [radix,RankOrder.slice,Fin.val_zero,Nat.add_zero]
      by_cases hm : m b = true <;> simp [hm,one]

theorem origin : RankOrder.slice (k := k) (mask a) 0 = a := by
  funext i; simp [RankOrder.slice,mask]

theorem proposals : width (mask a) (directory d 0) = count d a := by
  rw [blocks,origin]

theorem order : (run a (directory d 0)).rows =
    (fullProfiles d).map (fun j => (rank d a j).val) := by
  rw [run,(measured ..).1,RankOrder.order]
  simp [RankOrder.value]
  intro j _
  rw [origin a]

theorem length : (run a (directory d 0)).rows.length = entries d := by
  rw [order,List.length_map,fullProfiles_length]

theorem work : (run a (directory d 0)).visits + 1 ≤ 2*entries d := by
  rw [run,(measured ..).2,Nat.add_zero,← entries_eq d 0]
  exact linear _

theorem peak : (run a (directory d 0)).peak < entries d :=
  RankPeak.peak _ _ _ _ _ (by simp [entries_eq]) (entries_pos _)

end ATL.Complexity.ProposalStream
