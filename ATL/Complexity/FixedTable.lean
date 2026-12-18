import ATL.Complexity.FixedCompose

/-! A fixed transition table r with the three children of each producing
triple grouped under one existential choice. -/
namespace ATL.Complexity.FixedTable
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
open FixedCompose HardTriple HardRules
open HardStatic
open HardCompose (pair many arrow pick)

def request (k : Nat) (b : Branch) (x : Cell n a) :=
  someNext r (pair (tagCode n a k b) (cellCode k x))

def group (k : Nat) (v : Triple n a) :=
  pair (request r k .left v.1) (pair (request r k .center v.2.1) (request r k .right v.2.2))

def table (M : Machine n a) (k : Nat) :=
  many (tagCode n a k .center) (fun x =>
    arrow (cellCode k x) (pick (cellCode k x) (group r k)
      ((enumerate (triples n a)).filter fun v =>
        decide (M.localRule v.1 v.2.1 v.2.2 = x)))) (enumerate (cells n a))

variable (s : Bank c k w t j) (room : Room n a k c w) (i : Position w)
include s room

theorem request_ok (b : Branch) (x : Cell n a) :
    Prints r i A t (request r k b x) (child N b x) :=
  existsNext (conjunction (atom (tag_ok s room i b)) (atom (cell_ok s room i x)))

theorem group_ok (v : Triple n a) : Prints r i A t (group r k v) (family N v) :=
  conjunction (request_ok r s room i .left v.1)
    (conjunction (request_ok r s room i .center v.2.1) (request_ok r s room i .right v.2.2))

theorem table_ok (M : Machine n a) :
    Prints r i A t (table r M k) (localCheck M N) := by
  apply allList _ (atom (tag_ok s room i .center))
  intro x
  apply implies (atom (cell_ok s room i x))
  apply anyList _ (atom (cell_ok s room i x))
  exact group_ok r s room i

end ATL.Complexity.FixedTable
