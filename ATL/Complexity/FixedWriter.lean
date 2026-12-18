import ATL.Complexity.FixedRows
import ATL.Complexity.FixedTemporal

/-! Complete the binary writer from the blank work tape. Each remaining
clause returns to the same tape and the same two head positions. -/
namespace ATL.Complexity.FixedWriter
variable (r : Nat)
open Transducer Adjacent BinaryCounter RegisterMove RegisterAccess RegisterBranch Encoding
open ClaimGame HardNames HardDouble HardAccumulator HardAtomSpace OutputLoop
open HardLiveAtom HardRowBank FixedCompose
variable {c k n a : Nat} {w xs : Word} {t u : Tape} {j x : Nat}
local notation "D" => span k w.length
local notation "N" => names n a D
local notation "W" => widthAt c w
local notation "G" => offset c 7 w
local notation "I" => (0 : Position w)
open HardCompose (arrow inv pair)
open HardCounter HardLogic
variable {p : Nat}
open HardBitField
open HardAtomPrint

def program (M : Machine n a) (k : Nat) :=
  arrow (inv (HardFoldMachine.zero n a k).farther.farther)
    (pair (FixedTemporal.clock r n a k)
      (pair (FixedTemporal.movement r n a k) (FixedTable.table r M k).farther.farther))

def machine (M : Machine n a) (c k : Nat) :=
  (FixedRows.rows r M c k).chain (program r M k).runOn

theorem suffix (room : Room n a k c w) (s : RowState c k w t 0 0 0) (M : Machine n a) :
    Prints r I G t (program r M k) (HardGuard.rest M N D) :=
  FixedCompose.implies (negative (lift (lower s (HardFoldMachine.zero_run room I s.bank))
    (by simp [HardField.equals,FixedWire.fold,FixedWire.lit])))
    (FixedCompose.conjunction (FixedTemporal.clock_ok r room s)
      (FixedCompose.conjunction (FixedTemporal.movement_ok r room s) (FixedTemporal.table_ok r room s M)))

theorem complete (M : Machine n a) (k : Nat) :
    ∃ c : Nat, ∀ w : Word,
      let T := machine r M c k
      ∃ d, T.FirstHalt w d ∧ T.output w d = FixedMask.target r M k w ∧
        (T.run w d).input = 0 ∧ (T.run w d).head = offset c 7 w ∧
        RowState c k w (T.run w d).tape 0 0 0 ∧ T.space w d ≤ offset c 8 w := by
  obtain ⟨c,all⟩ := FixedRows.ready r M k
  refine ⟨c,fun w => ?_⟩
  obtain ⟨room,b,h,o,i,p,s,l⟩ := all w
  rw [FixedBlock.split,← List.append_assoc]
  exact HardSeedMachine.append h o i p s l (suffix r room s M)

theorem writer (M : Machine n a) (k : Nat) : LogSpaceMap (FixedMask.target r M k) := by
  obtain ⟨c,all⟩ := complete r M k
  refine ⟨_,1,machine r M c k,4+8*(3*c+2),fun w => ?_⟩
  obtain ⟨d,h,o,_,_,_,b⟩ := all w
  exact ⟨d,h,Nat.le_trans b (HardFullWriter.space_bound c w),o⟩

theorem timed (M : Machine n a) (k : Nat) : HardWriter.Timed (FixedMask.target r M k) :=
  HardWriter.ofSpace (writer r M k)

end ATL.Complexity.FixedWriter
