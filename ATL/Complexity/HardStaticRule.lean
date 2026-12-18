import ATL.Complexity.HardStatic

/-! A fixed transition table with the three children of each producing
triple grouped under one existential choice. -/
namespace ATL.Complexity.HardStaticRule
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
open HardStatic

def request (k : Nat) (b : Branch) (x : Cell n a) :=
  someNext (pair (tagCode n a k b) (cellCode k x))

def group (k : Nat) (v : Triple n a) :=
  pair (request k .left v.1) (pair (request k .center v.2.1) (request k .right v.2.2))

def table (M : Machine n a) (k : Nat) :=
  many (tagCode n a k .center) (fun x =>
    arrow (cellCode k x) (pick (cellCode k x) (group k)
      ((enumerate (triples n a)).filter fun v =>
        decide (M.localRule v.1 v.2.1 v.2.2 = x)))) (enumerate (cells n a))

variable (s : Bank c k w t j) (room : Room n a k c w) (i : Position w)
include s room

theorem request_ok (b : Branch) (x : Cell n a) :
    Prints i A t (request k b x) (child N b x) :=
  existsNext (conjunction (tag_ok s room i b) (cell_ok s room i x))

theorem group_ok (v : Triple n a) : Prints i A t (group k v) (family N v) :=
  conjunction (request_ok s room i .left v.1)
    (conjunction (request_ok s room i .center v.2.1) (request_ok s room i .right v.2.2))

theorem table_ok (M : Machine n a) :
    Prints i A t (table M k) (localCheck M N) := by
  apply allList _ (tag_ok s room i .center)
  intro x
  apply implies (cell_ok s room i x)
  apply anyList _ (cell_ok s room i x)
  exact group_ok s room i

end ATL.Complexity.HardStaticRule
