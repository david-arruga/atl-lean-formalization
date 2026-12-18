import ATL.Complexity.HardCompose

/-! The cell and tag offsets relative to twice the clock width are
fixed machine parameters. The same programs work for every input. -/
namespace ATL.Complexity.HardStatic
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

def tagCode (n a k : Nat) (b : Branch) :=
  (HardAtom.program n a k 2 (2+(branches.encode b).val)).farther

def cellCode (k : Nat) (x : Cell n a) :=
  (HardAtom.program n a k 2 (5+((cells n a).encode x).val)).farther

def test (k : Nat) (x : Cell n a) (b : Bool) :=
  if b then cellCode k x else inv (cellCode k x)

def accept (M : Machine n a) (k : Nat) :=
  let center := tagCode n a k .center
  pick center (fun b =>
    pick center (fun q => cellCode k (⟨b,some q⟩ : Cell n a))
      ((List.finRange n).filter fun q => M.answer q == some true)) (enumerate (symbols a))

def unique (n a k : Nat) :=
  pick (tagCode n a k .center) (fun x =>
    many (cellCode k x) (fun y => test k y (decide (y = x)))
      (enumerate (cells n a))) (enumerate (cells n a))

variable (s : Bank c k w t j) (room : Room n a k c w) (i : Position w)
include s room

theorem tag_ok (b : Branch) :
    Prints i A t (tagCode n a k b) (.atom ((N).tag b)) := by
  rw [Prints,tree,HardDeadlineWord.atom,List.append_nil]
  have home := s.valid.neighbours 4 (by decide)
  exact farther home home (HardAtom.tag_run s.ready room i b)

theorem cell_ok (x : Cell n a) :
    Prints i A t (cellCode k x) (.atom ((N).cell x)) := by
  rw [Prints,tree,HardDeadlineWord.atom,List.append_nil]
  have home := s.valid.neighbours 4 (by decide)
  exact farther home home (HardAtom.cell_run s.ready room i x)

theorem test_ok (x : Cell n a) (b : Bool) :
    Prints i A t (test k x b) (HardField.literal ((N).cell x) b) := by
  cases b
  · exact negative (cell_ok s room i x)
  · exact cell_ok s room i x

theorem accept_ok (M : Machine n a) :
    Prints i A t (accept M k) (accepting M N) := by
  apply anyList _ (tag_ok s room i .center)
  intro b
  apply anyList _ (tag_ok s room i .center)
  intro q
  exact cell_ok s room i ⟨b,some q⟩

theorem unique_ok : Prints i A t (unique n a k) (oneHot N) := by
  apply anyList _ (tag_ok s room i .center)
  intro x
  apply allList _ (cell_ok s room i x)
  intro y
  exact test_ok s room i y _

end ATL.Complexity.HardStatic
