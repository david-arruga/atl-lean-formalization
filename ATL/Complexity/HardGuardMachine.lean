import ATL.Complexity.HardGuard

/-! Extend the exact stream through the acceptance clause, AG tag,
one-hot cell constraint and time-zero guard. -/
namespace ATL.Complexity.HardGuardMachine
open Transducer Adjacent BinaryCounter RegisterMove RegisterAccess RegisterBranch Encoding
open ClaimGame HardNames HardDouble HardAccumulator
variable {c k n a : Nat} {w xs : Word} {t u : Tape}
open HardAtomSpace OutputLoop
local notation "D" => span k w.length
local notation "P" => count n a D
local notation "W" => widthAt c w
local notation "L" => offset c 3 w
local notation "H" => offset c 4 w
open HardAtomPrint HardAtomMarker
local notation "N" => names n a D
variable {j : Nat}
local notation "A" => offset c 5 w
open HardLiveAtom
open HardCompose HardTriple HardRules
open HardGuard HardStatic

def program (M : Machine n a) (k : Nat) :=
  before HardDeadlineWord.lead (HardAtomPrint.seq (accept M k)
    (before link (HardAtomPrint.seq (unique n a k)
      (before guardBits (HardFoldMachine.zero n a k)))))

theorem run (M : Machine n a) (room : Room n a k c w) (i : Position w)
    (s : Bank c k w t 0) : Call i A (program M k) t t true (block M k w) :=
  seq_run (literal_run i A t _) (seq_run (accept_ok s room i M)
    (seq_run (literal_run i A t _) (seq_run (unique_ok s room i)
      (seq_run (literal_run i A t _) (HardFoldMachine.zero_run room i s)))))

def machine (M : Machine n a) (c k : Nat) :=
  (HardDeadlineMachine.machine n a c k).chain (program M k).runOn

theorem prepared (M : Machine n a) (k : Nat) :
    ∃ c : Nat, ∀ w : Word,
      let T := machine M c k
      Room n a k c w ∧
      ∃ d, T.FirstHalt w d ∧ T.output w d = word M k w ∧
        (T.run w d).input = 0 ∧ (T.run w d).head = offset c 5 w ∧
        Bank c k w (T.run w d).tape 0 ∧ T.space w d ≤ offset c 6 w := by
  obtain ⟨c,all⟩ := HardDeadlineMachine.prepared n a k
  refine ⟨c,fun w => ?_⟩
  obtain ⟨room,b,h,o,i,p,s,l⟩ := all w
  exact ⟨room,HardDeadlineMachine.append h o i p s l (run M room 0 s)⟩

theorem space (M : Machine n a) (k : Nat) : LogSpaceMap (word M k) := by
  obtain ⟨c,all⟩ := prepared M k
  refine ⟨_,1,machine M c k,4+6*(3*c+2),fun w => ?_⟩
  obtain ⟨_,d,h,o,_,_,_,b⟩ := all w
  exact ⟨d,h,Nat.le_trans b (RootComplete.space_bound c w),o⟩

theorem timed (M : Machine n a) (k : Nat) : HardWriter.Timed (word M k) :=
  HardWriter.ofSpace (space M k)

end ATL.Complexity.HardGuardMachine
