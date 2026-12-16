import ATL.Complexity.MenuAnswer

/-! A family with one profile per state. The independent parameters
control the player count, the number of loops and the formula depth.
No coalition mask is needed in the formula. -/
namespace ATL.Complexity.MenuForced
open Encoding

def unitMenus (k : Nat) : Menus k := fun _ => ⟨1,by decide⟩

def chain (k : Nat) : Nat → InputFormula k 1
  | 0 => .atom 0
  | n+1 => .neg (chain k n)

def loops (k q n : Nat) : GameInput :=
  ⟨⟨k+1,by omega⟩,⟨1,by decide⟩,⟨q+1,by omega⟩,⟨0,Nat.succ_pos q⟩,
   fun s => ⟨#v[true],unitMenus (k+1),fun _ => s⟩,chain (k+1) n⟩

theorem one (k : Nat) : entries (unitMenus k) = 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [entries]
    change entries (unitMenus k) * 1 = 1
    rw [ih]

theorem length (k n : Nat) : (chain k n).decode.nodeCount = n+1 := by
  induction n <;> simp [chain,InputFormula.decode,Formula.nodeCount, *]

theorem profiles (k q n : Nat) : (loops k q n).game.transitionCount = q+1 := by
  rw [GameBounds.count_eq]
  change ((List.finRange (q+1)).map fun _ => entries (unitMenus (k+1))).sum = q+1
  rw [one]
  have h (ss : List (Fin (q+1))) : (ss.map fun _ => 1 : List Nat).sum = ss.length := by
    induction ss <;> simp [*,Nat.add_comm]
  rw [h,List.length_finRange]

theorem noActive (k q n : Nat) :
    MenuVolume.active (SharedTable.dense (loops k q n)) = 0 := by
  have b := MenuVolume.bound (loops k q n)
  rw [profiles] at b
  change _ + (q+1) ≤ q+1 at b
  omega

end ATL.Complexity.MenuForced
