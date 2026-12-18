import ATL.Complexity.FixedStart

/-! The exact prefix ending immediately before the initial row. -/
namespace ATL.Complexity.FixedBlock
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
open HardLogic HardDeadline HardDeadlineWord HardStatic

open FixedWire FixedMask
open HardGuard (guardBits rest)
variable (r : Nat)
def link := negBits ++ agBits r ++ lead
def block (M : Machine n a) (k : Nat) (w : Word) :=
  let d := span k w.length
  let ns := names n a d
  lead ++ (tree (accepting M ns) ++ (link r ++ (tree (oneHot ns) ++
    (guardBits ++ tree (HardField.equals ns.time d 0)))))

def word (M : Machine n a) (k : Nat) (w : Word) :=
  FixedStart.initialWord r n a k w ++ block r M k w

theorem header (M : Machine n a) (k : Nat) (w : Word) :
    target r M k w = FixedHeader.bits r n a k w.length ++ wire r (formula M (names n a (span k w.length)) (span k w.length) w) := by
  rw [FixedHeader.bits,← putHeader_append,← putHeader_append,List.nil_append]
  rfl

theorem split (M : Machine n a) (k : Nat) (w : Word) :
    let d := span k w.length
    let ns := names n a d
    target r M k w = word r M k w ++
      (tree (HardSeed.seed M ns d w) ++ negBits ++ wire r (rest M ns d)) := by
  intro d ns
  rw [header]
  change FixedHeader.bits r n a k w.length ++ wire r (formula M ns d w) = _
  have deadline : tree (HardField.equals ns.time d (Circular.horizon d)) =
      HardDeadline.bits n a k w := by
    unfold tree HardField.equals
    rw [allBits _ _ _ (by simp),List.append_nil]
    rfl
  rw [formula,pair_bits,plain r (f := HardField.equals ns.time d (Circular.horizon d)) (by simp [HardField.equals,fold,lit]),deadline,pair_bits,ag_bits,rule]
  change _ ++ (_ ++ _ ++ (lead ++ _ ++ _ ++
    (agBits r ++ wire r (both (oneHot ns)
      (both (imp (HardField.equals ns.time d 0) (HardSeed.seed M ns d w)) (rest M ns d)))))) = _
  rw [pair_bits,pair_bits,arrow_bits]
  rw [plain r (f := accepting M ns) (by simp [accepting,anyOf,Plain,fold]),
    plain r (f := oneHot ns) (by simp [oneHot,anyOf,Plain,fold,lit]),
    plain r (f := HardField.equals ns.time d 0) (by simp [HardField.equals,fold,lit]),
    plain r (f := HardSeed.seed M ns d w) (by
      simp [HardSeed.seed,HardField.equals,anyOf,imp,both,Plain,fold,lit])]
  simp only [word,FixedStart.initialWord,block,link,guardBits,List.append_assoc]
  rfl

end ATL.Complexity.FixedBlock
