import ATL.Complexity.HardFoldMachine

/-! The exact prefix ending immediately before the initial row. -/
namespace ATL.Complexity.HardGuard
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

def agBits : Word := [true,false,false,false]
def link := negBits ++ agBits ++ lead
def guardBits := negBits ++ lead ++ orBits ++ negBits

def block (M : Machine n a) (k : Nat) (w : Word) :=
  let d := span k w.length
  let ns := names n a d
  lead ++ (tree (accepting M ns) ++ (link ++ (tree (oneHot ns) ++
    (guardBits ++ tree (HardField.equals ns.time d 0)))))

def word (M : Machine n a) (k : Nat) (w : Word) :=
  HardDeadlineWord.word n a k w ++ block M k w

def rest {p : Nat} (M : Machine n a) (ns : Names n a p) (d : Nat) :=
  imp (.neg (HardField.equals ns.time d 0))
    (both (HardStep.clock ns.time d) (both (movement ns d) (localCheck M ns)))

theorem pair_bits {p : Nat} (f g : F p) :
    tree (both f g) = lead ++ tree f ++ negBits ++ tree g := by
  change putTree (both f g).toInput [] = _
  rw [HardFirstAtom.conjunction,HardFoldMachine.put]
  simp only [List.append_assoc]
  rfl

theorem ag_bits {p : Nat} (f : F p) : tree (ag f) = agBits ++ tree f := rfl

theorem arrow_bits {p : Nat} (f g : F p) :
    tree (imp f g) = orBits ++ negBits ++ tree f ++ tree g := by
  change orBits ++ (negBits ++ putTree f.toInput (tree g)) = _
  rw [HardFoldMachine.put]
  simp only [List.append_assoc]

theorem split (M : Machine n a) (k : Nat) (w : Word) :
    let d := span k w.length
    let ns := names n a d
    HardWriter.target M k w = word M k w ++
      (tree (HardSeed.seed M ns d w) ++ negBits ++ tree (rest M ns d)) := by
  intro d ns
  rw [HardHeader.target]
  change HardHeader.bits n a k w.length ++ tree (formula M ns d w) = _
  have deadline : tree (HardField.equals ns.time d (Circular.horizon d)) =
      HardDeadline.bits n a k w := by
    unfold tree HardField.equals
    rw [allBits _ _ _ (by simp),List.append_nil]
    rfl
  rw [formula,pair_bits,deadline,pair_bits,ag_bits,rule]
  change _ ++ (_ ++ _ ++ (lead ++ _ ++ _ ++
    (agBits ++ tree (both (oneHot ns)
      (both (imp (HardField.equals ns.time d 0) (HardSeed.seed M ns d w)) (rest M ns d)))))) = _
  rw [pair_bits,pair_bits,arrow_bits]
  simp only [word,HardDeadlineWord.word,block,link,guardBits,List.append_assoc]
  rfl

end ATL.Complexity.HardGuard
