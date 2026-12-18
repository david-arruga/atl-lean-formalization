import ATL.Complexity.HardRange

/-! Emit the positive deadline literals and the terminal tautology.
Each iteration uses the current counter and returns to marker five. -/
namespace ATL.Complexity.HardDeadline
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
open HardFirstAtom

def negBits : Word := [false,false,true]
def orBits : Word := [false,true,false]
def chunk {p : Nat} (v : Fin p) := introBits ++ HardAtom.bits v ++ negBits
def ending {p : Nat} (v : Fin p) :=
  orBits ++ HardAtom.bits v ++ negBits ++ HardAtom.bits v

def part (n a k : Nat) :=
  HardAtomPrint.seq (literal introBits)
    (HardAtomPrint.seq (HardLiveAtom.program n a k 0) (literal negBits))

def finish (n a k : Nat) :=
  let atom := (HardAtom.program n a k 0 0).farther
  HardAtomPrint.seq (literal orBits)
    (HardAtomPrint.seq atom (HardAtomPrint.seq (literal negBits) atom))

def program (n a k : Nat) :=
  HardAtomPrint.seq (HardRange.loop k 0 (part n a k)) (finish n a k)

def bits (n a k : Nat) (w : Word) :=
  let d := span k w.length
  let f := (names n a d).time
  (List.range d).flatMap (fun j => chunk (f j)) ++ ending (f 0)

variable (room : Room n a k c w) (i : Position w)
include room

theorem part_run (s : Bank c k w t j) (lt : j < D) :
    Call i A (part n a k) t t true (chunk ((N).time j)) := by
  rw [chunk,List.append_assoc]
  exact seq_run (literal_run i A t _) (seq_run (HardLiveAtom.time_run s i room lt)
    (literal_run i A t _))

theorem finish_run (s : Bank c k w t 0) :
    Call i A (finish n a k) t t true (ending ((N).time 0)) := by
  have home := s.valid.neighbours 4 (by decide)
  have atom := farther home home (HardAtom.time_run s.ready room i 0 (by unfold span; omega))
  simp only [ending,List.append_assoc]
  exact seq_run (literal_run i A t _) (seq_run atom (seq_run (literal_run i A t _) atom))

theorem run (s : Bank c k w t 0) :
    Call i A (program n a k) t t true (bits n a k w) := by
  have fit : D+0 < 2^W := by unfold Room count at room; omega
  have body := HardRange.run (R := part n a k) (fields := fun j => chunk ((N).time j))
    fit (fun _ lt _ bank => part_run room i bank lt) s
  exact seq_run body (finish_run room i s)

end ATL.Complexity.HardDeadline
