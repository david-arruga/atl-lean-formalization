import ATL.Complexity.HardTemporal

/-! Complete the binary writer from the blank work tape. Each remaining
clause returns to the same tape and the same two head positions. -/
namespace ATL.Complexity.HardFullWriter
open Transducer Adjacent BinaryCounter RegisterMove RegisterAccess RegisterBranch Encoding
open ClaimGame HardNames HardDouble HardAccumulator HardAtomSpace OutputLoop
open HardLiveAtom HardRowBank HardCompose
variable {c k n a : Nat} {w xs : Word} {t u : Tape} {j x : Nat}
local notation "D" => span k w.length
local notation "N" => names n a D
local notation "W" => widthAt c w
local notation "G" => offset c 7 w
local notation "I" => (0 : Position w)
open HardCounter HardLogic
variable {p : Nat}
open HardBitField
open HardAtomPrint

def program (M : Machine n a) (k : Nat) :=
  arrow (inv (HardFoldMachine.zero n a k).farther.farther)
    (pair (HardTemporal.clock n a k)
      (pair (HardTemporal.movement n a k) (HardStaticRule.table M k).farther.farther))

def machine (M : Machine n a) (c k : Nat) :=
  (HardSeedMachine.machine M c k).chain (program M k).runOn

theorem suffix (room : Room n a k c w) (s : RowState c k w t 0 0 0) (M : Machine n a) :
    Prints I G t (program M k) (HardGuard.rest M N D) :=
  HardCompose.implies (negative (lower s (HardFoldMachine.zero_run room I s.bank)))
    (HardCompose.conjunction (HardTemporal.clock_ok room s)
      (HardCompose.conjunction (HardTemporal.movement_ok room s) (HardTemporal.table_ok room s M)))

theorem complete (M : Machine n a) (k : Nat) :
    ∃ c : Nat, ∀ w : Word,
      let T := machine M c k
      ∃ d, T.FirstHalt w d ∧ T.output w d = HardWriter.target M k w ∧
        (T.run w d).input = 0 ∧ (T.run w d).head = offset c 7 w ∧
        RowState c k w (T.run w d).tape 0 0 0 ∧ T.space w d ≤ offset c 8 w := by
  obtain ⟨c,all⟩ := HardSeedMachine.prepared M k
  refine ⟨c,fun w => ?_⟩
  obtain ⟨room,b,h,o,i,p,s,l⟩ := all w
  rw [HardSeedMachine.split]
  exact HardSeedMachine.append h o i p s l (suffix room s M)

theorem space_bound (c : Nat) (w : Word) :
    offset c 8 w ≤ (4+8*(3*c+2))*(w.length+2).log2 := by
  have pos : 1 ≤ (w.length+2).log2 := Nat.le_of_not_gt fun h => by
    have := (Nat.log2_lt (by omega : w.length+2 ≠ 0)).mp h
    omega
  have hh := LengthRegister.width_bound w.length
  unfold offset LengthNavigation.boundary widthAt
  rw [Nat.add_mul 4,Nat.mul_assoc 8,Nat.add_mul (3*c)]
  have mul := Nat.mul_le_mul_left c (show (LengthRegister.bits w.length).length + 1 ≤
    3 * (w.length+2).log2 by omega)
  rw [← Nat.mul_assoc,Nat.mul_comm c 3] at mul
  exact Nat.add_le_add (by omega) (Nat.mul_le_mul_left _ (by omega))

theorem writer (M : Machine n a) (k : Nat) : LogSpaceMap (HardWriter.target M k) := by
  obtain ⟨c,all⟩ := complete M k
  refine ⟨_,1,machine M c k,4+8*(3*c+2),fun w => ?_⟩
  obtain ⟨d,h,o,_,_,_,b⟩ := all w
  exact ⟨d,h,Nat.le_trans b (space_bound c w),o⟩

theorem timed (M : Machine n a) (k : Nat) : HardWriter.Timed (HardWriter.target M k) :=
  HardWriter.ofSpace (writer M k)

end ATL.Complexity.HardFullWriter
