import ATL.Complexity.HardAtom

/-! The first time literal is positive for every input and exponent.
Two nested conjunctions precede it in the canonical prefix code. -/
namespace ATL.Complexity.HardFirstAtom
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
open HardLogic HardField HardRules

def introBits : Word := [false,false,true,false,true,false,false,false,true]

theorem conjunction {p : Nat} (f g : F p) (tail : Word) :
    putTree (both f g).toInput tail =
      introBits ++ putTree f.toInput (putTree (CTL.Formula.neg g).toInput tail) := by
  rfl

theorem first {p d : Nat} (f : Field p) (g : F p) (pos : 0 < d) :
    ∃ tail, putTree (both (equals f d (Circular.horizon d)) g).toInput [] =
      (introBits ++ introBits ++ HardAtom.bits (f 0)) ++ tail := by
  cases d with
  | zero => omega
  | succ d =>
    rw [conjunction,equals,List.range_succ_eq_map]
    simp only [every,List.foldr_cons]
    rw [conjunction]
    have lit : HardField.literal (f 0) ((Circular.horizon (d+1)).testBit 0) = .atom (f 0) := by
      simp [HardField.literal,Circular.horizon]
    rw [lit,CTL.Formula.toInput,putTree]
    simp only [HardAtom.bits,List.append_assoc,List.cons_append,List.nil_append]
    simp only [← putIndex_append,List.nil_append]
    exact ⟨_,rfl⟩

def word (n a k : Nat) (w : Word) :=
  HardHeader.bits n a k w.length ++ (introBits ++ introBits ++ HardAtom.bits ((names n a (span k w.length)).time 0))

theorem split (M : Machine n a) (k : Nat) (w : Word) :
    ∃ tail, HardWriter.target M k w = word n a k w ++ tail := by
  rw [HardHeader.target]
  have pos : 0 < span k w.length := by unfold span; omega
  obtain ⟨tail,eq⟩ := first ((names n a (span k w.length)).time)
    (both (accepting M (names n a (span k w.length)))
      (ag (rule M (names n a (span k w.length)) (span k w.length) w))) pos
  exact ⟨tail,(congrArg (HardHeader.bits n a k w.length ++ ·) eq).trans
    (List.append_assoc ..).symm⟩

end ATL.Complexity.HardFirstAtom
