import ATL.Complexity.HardStaticRule

/-! A machine loop for arbitrary right-associated Boolean folds of
length d+z. The caller supplies the indexed body and the final atom. -/
namespace ATL.Complexity.HardFoldMachine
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
open HardLogic HardDeadline HardFirstAtom

def item (R : Routine) :=
  HardAtomPrint.seq (literal introBits) (HardAtomPrint.seq R (literal negBits))

def program (k z : Nat) (R S : Routine) :=
  HardAtomPrint.seq (HardRange.loop k z (item R)) (alt S (inv S))

variable {p : Nat}
def piece (f : F p) := introBits ++ (tree f ++ negBits)

theorem put (f : F p) (tail : Word) :
    putTree f.toInput tail = tree f ++ tail := by
  rw [tree,← putTree_append,List.nil_append]

theorem fields (l : List Nat) (v : Fin p) (body : Nat → F p) :
    tree (every v l body) = l.flatMap (fun j => piece (body j)) ++ tree (top v) := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    change putTree (both (body j) (every v l body)).toInput [] = _
    rw [HardFirstAtom.conjunction,put]
    have neg : putTree (CTL.Formula.neg (every v l body)).toInput [] =
        negBits ++ tree (every v l body) := rfl
    rw [neg,ih]
    simp only [piece,List.flatMap_cons,List.append_assoc]

theorem run {R S : Routine} {v : Fin p} {body : Nat → F p} (i : Position w)
    (s : Bank c k w t 0) (z : Nat) (fit : D+z < 2^W)
    (emit : ∀ j < D+z, ∀ u, Bank c k w u j → Prints i A u R (body j))
    (base : Prints i A t S (.atom v)) :
    Prints i A t (program k z R S) (every v (List.range (D+z)) body) := by
  rw [Prints,fields]
  apply seq_run _ (choice base (negative base))
  apply HardRange.run fit _ s
  intro j lt u bank
  exact seq_run (literal_run i A u introBits)
    (seq_run (emit j lt u bank) (literal_run i A u negBits))

def zero (n a k : Nat) :=
  program k 0 (inv (HardLiveAtom.program n a k 0)) (HardAtom.program n a k 0 0).farther

theorem zero_run (room : Room n a k c w) (i : Position w) (s : Bank c k w t 0) :
    Prints i A t (zero n a k) (HardField.equals (N).time D 0) := by
  apply run i s 0 (by unfold Room count at room; omega)
  · intro j h u bank
    simp only [Nat.zero_testBit,HardField.literal,Bool.false_eq_true,if_false]
    apply negative
    rw [Prints,tree,HardDeadlineWord.atom,List.append_nil]
    exact HardLiveAtom.time_run bank i room h
  · rw [Prints,tree,HardDeadlineWord.atom,List.append_nil]
    have home := s.valid.neighbours 4 (by decide)
    exact farther home home (HardAtom.time_run s.ready room i 0 (by unfold span; omega))

end ATL.Complexity.HardFoldMachine
