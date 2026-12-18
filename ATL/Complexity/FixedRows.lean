import ATL.Complexity.FixedBlock

/-! Extend the exact stream through the acceptance clause, AG tag,
one-hot cell constraint and time-zero guard. -/
namespace ATL.Complexity.FixedRows
variable (r : Nat)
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
open HardGuard (guardBits)
open FixedBlock HardStatic

def program (M : Machine n a) (k : Nat) :=
  before HardDeadlineWord.lead (HardAtomPrint.seq (accept M k)
    (before (link r) (HardAtomPrint.seq (unique n a k)
      (before guardBits (HardFoldMachine.zero n a k)))))

theorem run (M : Machine n a) (room : Room n a k c w) (i : Position w)
    (s : Bank c k w t 0) : Call i A (program r M k) t t true (block r M k w) :=
  seq_run (literal_run i A t _) (seq_run (accept_ok s room i M)
    (seq_run (literal_run i A t _) (seq_run (unique_ok s room i)
      (seq_run (literal_run i A t _) (HardFoldMachine.zero_run room i s)))))

def machine (M : Machine n a) (c k : Nat) :=
  (FixedStart.deadline r n a c k).chain (program r M k).runOn

theorem prepared (M : Machine n a) (k : Nat) :
    ∃ c : Nat, ∀ w : Word,
      let T := machine r M c k
      Room n a k c w ∧
      ∃ d, T.FirstHalt w d ∧ T.output w d = word r M k w ∧
        (T.run w d).input = 0 ∧ (T.run w d).head = offset c 5 w ∧
        Bank c k w (T.run w d).tape 0 ∧ T.space w d ≤ offset c 6 w := by
  obtain ⟨c,all⟩ := FixedStart.ready r n a k
  refine ⟨c,fun w => ?_⟩
  obtain ⟨room,b,h,o,i,p,s,l⟩ := all w
  exact ⟨room,HardDeadlineMachine.append h o i p s l (run r M room 0 s)⟩

open HardRowBank
def rows (M : Machine n a) (c k : Nat) :=
  (HardRowStart.grow (machine r M c k)).chain (HardSeedMachine.program M k).runOn

theorem ready (M : Machine n a) (k : Nat) :
    ∃ c : Nat, ∀ w : Word,
      let T := rows r M c k
      Room n a k c w ∧
      ∃ d, T.FirstHalt w d ∧ T.output w d = word r M k w ++
        (tree (HardSeed.seed M (names n a (span k w.length)) (span k w.length) w) ++ HardDeadline.negBits) ∧
        (T.run w d).input = 0 ∧ (T.run w d).head = offset c 7 w ∧
        RowState c k w (T.run w d).tape 0 0 0 ∧ T.space w d ≤ offset c 8 w := by
  obtain ⟨c,all⟩ := prepared r M k
  refine ⟨c,fun w => ?_⟩
  obtain ⟨room,b,h,o,i,p,s,l⟩ := all w
  obtain ⟨_,first,out,pos,home,ready,bound⟩ := HardRowStart.allocate h o i p s l
  exact ⟨room,HardSeedMachine.append first out pos home ready bound
    (seq_run (HardSeedPrint.run room ready M) (literal_run 0 _ _ HardDeadline.negBits))⟩

end ATL.Complexity.FixedRows
