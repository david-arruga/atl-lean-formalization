import ATL.Complexity.FixedHeader
import ATL.Complexity.RootComplete

/-! Retain the exact first unused work cell through both headers, then
allocate one more marker and initialize the live index to zero. -/
namespace ATL.Complexity.FixedStart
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

open HardPayloadStart (extended cleared)
def writer (n a c k : Nat) := FixedHeader.finish r (HardDouble.machine c k) n a

theorem fresh (n a k : Nat) :
    ∃ c : Nat, ∀ w : Word,
      let T := writer r n a c k
      Room n a k c w ∧
      ∃ d, T.FirstHalt w d ∧ T.output w d = FixedHeader.bits r n a k w.length ∧
        (T.run w d).input = 0 ∧ (T.run w d).head = offset c 4 w ∧
        ClockPower.Ready c k w (T.run w d).tape ∧ T.space w d ≤ offset c 5 w := by
  obtain ⟨c,_,limits⟩ := Adjacent.stream_bank (n+1) (a+1) k 4
  refine ⟨c,fun w => ?_⟩
  have cap := (limits w).1
  obtain ⟨base,powers⟩ := ClockBase.capacity (n+1) (a+1) k w.length
  have init := ClockPower.powers
    (ClockBase.loaded (c := c) w (by decide : 0 < 4) (Nat.lt_of_le_of_lt base cap))
    (e := k) (fun i le => Nat.lt_of_le_of_lt (powers i le) cap)
  have room := Nat.lt_of_le_of_lt (reserve n a k w.length) cap
  have fit : 2*span k w.length < 2^widthAt c w := by unfold count at room; omega
  obtain ⟨t,ready,stage⟩ := load init fit
  obtain ⟨d,h,o,i,p,eq,b⟩ := FixedHeader.restore r n a ready stage
  exact ⟨room,d,h,o,i,p,eq.symm ▸ ready,b⟩

def machine (n a c k : Nat) :=
  ((writer r n a c k).chain Adjacent.extend).chain RootLoop.clear.runOn

theorem prepared (n a k : Nat) :
    ∃ c : Nat, ∀ w : Word,
      let T := machine r n a c k
      Room n a k c w ∧
      ∃ d, T.FirstHalt w d ∧ T.output w d = FixedHeader.bits r n a k w.length ∧
        (T.run w d).input = 0 ∧ (T.run w d).head = offset c 5 w ∧
        Bank c k w (T.run w d).tape 0 ∧ T.space w d ≤ offset c 6 w := by
  obtain ⟨c,all⟩ := fresh r n a k
  refine ⟨c,fun w => ?_⟩
  obtain ⟨room,b,h,o,i,p,s,l⟩ := all w
  obtain ⟨d,halt,pos,home,tape,out,bound⟩ :=
    RootComplete.allocateAt h i p (HardAtomBank.valid s) l
  have bank := cleared s
  obtain ⟨v,last,eq,word,space⟩ := chain_run (RootLoop.clearing (extended s)) halt pos home tape
  rw [List.append_nil,out,o] at word
  refine ⟨room,v,last,word,?_,?_,?_,Nat.le_trans (Nat.le_of_eq space) bound⟩
  all_goals unfold machine; rw [eq]
  · rfl
  · rfl
  · exact bank

def deadline (n a c k : Nat) :=
  (machine r n a c k).chain (HardDeadlineMachine.program n a k).runOn

def initialWord (n a k : Nat) (w : Word) :=
  FixedHeader.bits r n a k w.length ++
    (HardDeadlineWord.lead ++ HardDeadline.bits n a k w ++ HardDeadline.negBits)

theorem ready (n a k : Nat) :
    ∃ c : Nat, ∀ w : Word,
      let T := deadline r n a c k
      Room n a k c w ∧
      ∃ d, T.FirstHalt w d ∧ T.output w d = initialWord r n a k w ∧
        (T.run w d).input = 0 ∧ (T.run w d).head = offset c 5 w ∧
        Bank c k w (T.run w d).tape 0 ∧ T.space w d ≤ offset c 6 w := by
  obtain ⟨c,all⟩ := prepared r n a k
  refine ⟨c,fun w => ?_⟩
  obtain ⟨room,b,h,o,i,p,s,l⟩ := all w
  have run := seq_run (literal_run 0 _ _ HardDeadlineWord.lead) (seq_run (HardDeadline.run room 0 s)
    (literal_run 0 _ _ HardDeadline.negBits))
  rw [← List.append_assoc] at run
  exact ⟨room,HardDeadlineMachine.append h o i p s l run⟩

end ATL.Complexity.FixedStart
