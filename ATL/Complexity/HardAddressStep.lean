import ATL.Complexity.HardRowCopy

/-! Emit the current address literal, advance its bit index and
compare with the first excluded bit. -/
namespace ATL.Complexity.HardAddressStep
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
variable {x y : Nat} {v : Tape}
local notation "B" => offset c 6 w
local notation "G" => offset c 7 w
local notation "I" => (0 : Position w)
open HardRowBank

def field (n a k : Nat) (b : Bool) :=
  let atom := HardLiveAtom.program n a k 1
  if b then atom else inv atom

def printBit (n a k : Nat) :=
  Control.branch HardHalf.pop (fun b => (HardFoldMachine.item (field n a k b)).farther.farther)

def next (k : Nat) := Control.branch (call true 1) (fun _ => HardLimit.test k 2)

def program (n a k : Nat) :=
  Control.branch (printBit n a k) (fun _ => (next k).farther.farther)

def part (n a k : Nat) (w : Word) (j : Nat) (b : Bool) :=
  HardFoldMachine.piece (HardField.literal ((names n a (span k w.length)).place j) b)

theorem field_run (s : RowState c k w t j x y) (room : Room n a k c w)
    (lt : j < D+2) (b : Bool) :
    Prints I A t (field n a k b) (HardField.literal ((N).place j) b) := by
  have atom : Prints I A t (HardLiveAtom.program n a k 1) (.atom ((N).place j)) := by
    rw [Prints,tree,HardDeadlineWord.atom,List.append_nil]
    exact HardLiveAtom.place_run s.bank I room lt
  cases b
  · exact negative atom
  · exact atom

theorem emit (s : RowState c k w t j x y) (room : Room n a k c w)
    (lt : j < D+2) :
    ∃ u, Call I G (printBit n a k) t u true (part n a k w j (y.testBit 0)) ∧
      RowState c k w u j x (y/2) ∧ Change c 6 w t u := by
  obtain ⟨u,go,st,F⟩ := pop s
  have send := seq_run (literal_run I A u HardFirstAtom.introBits)
    (seq_run (field_run st room lt (y.testBit 0)) (literal_run I A u HardDeadline.negBits))
  exact ⟨u,branch (xs := []) (f := y.testBit 0) (fun b => (HardFoldMachine.item (field n a k b)).farther.farther)
    go (lower st send),st,F⟩

theorem increment (s : RowState c k w t j x y) (fit : D+2 < 2^W)
    (lt : j < D+2) :
    ∃ u, Call I G (next k).farther.farther t u (decide (j+1 = D+2)) [] ∧
      RowState c k w u (j+1) x y ∧ Change c 4 w t u := by
  obtain ⟨ds,len,stored,val⟩ := s.bank.index
  have ok : flag true ds = false := by
    cases e : flag true ds with
    | false => rfl
    | true =>
      have bad := (overflow_iff ds).mp e
      rw [len,val] at bad
      omega
  have inc := slot_call (i := I) true s.bank.valid (by decide : 4 < 5)
    (by decide) len stored (show offset c 0 w ≤ H by unfold offset; omega)
  rw [ok] at inc
  have mid := HardRange.replace s.bank ((width true ds).trans len)
  rw [succ_of_no_overflow ds ok,val] at mid
  have F := write len stored (width true ds)
  have valid := valid_update true s.valid (by decide : 4 < 8) len
  have go := branch (fun _ => HardLimit.test k 2) (quiet inc)
    (HardLimit.check mid I 2 fit)
  have up := farther (s.valid.neighbours 5 (by decide)) (valid.neighbours 5 (by decide)) go
  exact ⟨_,farther (s.valid.neighbours 6 (by decide)) (valid.neighbours 6 (by decide)) up,
    ⟨mid,valid,keep F (by decide) s.outer,keep F (by decide) s.copy⟩,F⟩

end ATL.Complexity.HardAddressStep
