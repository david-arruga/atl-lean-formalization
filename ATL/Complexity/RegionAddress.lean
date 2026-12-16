import ATL.Complexity.RegionRoot

/-! Address bounds for live child rows and the next free stack slot.
Old bits are read strictly below the interval of the copy path. -/
namespace ATL.Complexity.RegionAddress
open RegionBank RegionStack SharedSchedule WordPath
variable {q r N : Nat} {v : Mem} {st : Stack q}

theorem child (h : Holds v r st) (ht : v.top ≤ r) (cap : r ≤ N)
    (j : Nat) (hj : j < v.top) (i : Fin q) :
    j < N ∧ v.ids j < r ∧ v.ids j*q+i.val < r*q ∧ r*q ≤ N*q := by
  have b := RegionProgram.live h j hj
  have l := Nat.mul_le_mul_right q b
  rw [Nat.succ_mul] at l
  exact ⟨by omega,b,by omega,Nat.mul_le_mul_right _ cap⟩

theorem store (ht : v.top ≤ r) (cap : r < N) (a : Nat) (ok : a ≤ v.top)
    (f : Fin q → Bool) :
    v.top-a+a = v.top ∧ v.top-a < N ∧ v.top-a+1 ≤ r+1 ∧
    Path (copy r f) (N*q+N) ⟨0,v.bits⟩ q ⟨q,write r f v.bits⟩ ∧
    ∀ j, j < r*q → write r f v.bits j = v.bits j := by
  obtain ⟨p,_,e⟩ := RegionBank.path r f v.bits N cap
  exact ⟨by omega,by omega,by omega,p,fun j l => e j (.inl l)⟩

end ATL.Complexity.RegionAddress
