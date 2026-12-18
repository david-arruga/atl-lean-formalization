import ATL.Complexity.HardAtomBank

/-! Add m copies of the clock width and a fixed offset. The marker uses
the significant bits of the predecessor of the atom count. -/
namespace ATL.Complexity.HardAtomMarker
open Transducer Adjacent BinaryCounter RegisterMove RegisterAccess RegisterBranch Encoding
open ClaimGame HardNames HardDouble HardAccumulator
variable {c k n a : Nat} {w xs : Word} {t u : Tape}
open HardAtomSpace OutputLoop
local notation "D" => span k w.length
local notation "P" => count n a D
local notation "W" => widthAt c w
local notation "L" => offset c 3 w
local notation "H" => offset c 4 w

def shift (k m z : Nat) :=
  Control.branch (StateCount.affine (4-power k) 1 (4-work k) m z)
    (fun _ => StateCount.affine 4 1 (4-work k) m 0)

def marker (n a k : Nat) :=
  Control.branch (shift k 2 (4+cellCount n a)) (fun _ => IndexMarker.bump)

variable (s : ClockPower.Ready c k w t) (i : Position w)
include s

theorem shift_run (len : xs.length = W) (m z : Nat) (fit : value xs + m*D + z < 2^W) :
    ∃ ys f, ys.length = W ∧ value ys = value xs + m*D + z ∧
      StateCount.Run c i (shift k m z) (layout L xs t) (layout L ys t) f := by
  have split : m*D = m*((w.length+2)^k) + m*(w.length+2) := by
    rw [span,Nat.add_assoc,Nat.mul_add]
  rw [split] at fit
  obtain ⟨ds,_,sz,v,one⟩ := HardAtomBank.affine s i (positions k).1 (sources s).1 len m z
    (by omega)
  obtain ⟨ys,f,l,e,two⟩ := HardAtomBank.affine s i (positions k).2 (sources s).2.1 sz m 0
    (by omega)
  exact ⟨ys,f,l,by rw [split]; omega,Exec.branching
    (fun _ => StateCount.affine 4 1 (4-work k) m 0) one two⟩

theorem marker_run (room : Room n a k c w) :
    ∃ ys, ys.length = W ∧ value ys = 2^indexWidth P ∧
      StateCount.Run c i (marker n a k) t (layout L ys t) false := by
  have fit := marked room ((names n a D).tag .center)
  unfold PaddedIndex.marked at fit
  have cap : 2^indexWidth P < 2^W := by omega
  have hp : 1 < P := by unfold count; omega
  have eq : value (Multiply.cleared c w) + 2*D + (4+cellCount n a) = P-1 := by
    rw [Multiply.cleared,Transfer.zeros]
    unfold count
    omega
  obtain ⟨xs,_,len,val,load⟩ := shift_run s i (xs := Multiply.cleared c w)
    List.length_replicate 2 (4+cellCount n a) (by rw [eq]; unfold Room at room; omega)
  rw [eq] at val
  have width : RootIndex.significant (value xs) = indexWidth P := by
    rw [RootIndex.significant,if_neg (by omega),val,indexWidth]
  rw [show layout L (Multiply.cleared c w) t = t from (sources s).2.2.2] at load
  obtain ⟨ys,l,v,bump⟩ := IndexMarker.bump_run i (HardAtomBank.valid s) xs len
    (by omega) (by rwa [width])
  rw [width] at v
  exact ⟨ys,l,v,Exec.branching (fun _ => IndexMarker.bump) load bump⟩

end ATL.Complexity.HardAtomMarker
