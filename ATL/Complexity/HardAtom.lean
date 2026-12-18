import ATL.Complexity.HardAtomPrint

/-! Emit a complete atom with an identifier m*d+z. Both parameters
belong to finite control. The clock width d depends on the input. -/
namespace ATL.Complexity.HardAtom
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

def bits {p : Nat} (v : Fin p) := [false,false,false] ++ putIndex v []

def prep (n a k m z : Nat) :=
  Control.branch (marker n a k) (fun _ => HardAtomMarker.shift k m z)

def field (n a k m z : Nat) :=
  Control.branch (prep n a k m z) (fun _ => LiveTarget.scanner)

def program (n a k m z : Nat) :=
  HardAtomPrint.seq (literal [false,false,false]) (field n a k m z)

variable (s : ClockPower.Ready c k w t) (room : Room n a k c w) (i : Position w)
include s room

theorem prepared (m z : Nat) (fit : 2^indexWidth P + (m*D+z) < 2^W) :
    ∃ ys f, ys.length = W ∧ value ys = 2^indexWidth P + (m*D+z) ∧
      StateCount.Run c i (prep n a k m z) t (layout L ys t) f := by
  obtain ⟨ds,len,val,start⟩ := marker_run s i room
  obtain ⟨ys,f,l,v,run⟩ := shift_run s i len m z (by omega)
  exact ⟨ys,f,l,by omega,Exec.branching (fun _ => HardAtomMarker.shift k m z) start run⟩

theorem run (m z : Nat) (v : Fin P) (eq : v.val = m*D+z) :
    Call i H (program n a k m z) t t true (bits v) := by
  have fit := marked room v
  rw [PaddedIndex.marked,eq] at fit
  obtain ⟨ys,f,len,val,start⟩ := prepared s room i m z fit
  rw [← eq] at val
  have last := HardAtomPrint.scan i v s len val
  exact seq_run (literal_run i H t [false,false,false])
    (branch (fun _ => LiveTarget.scanner) (quiet start) last)

theorem time_run (j : Nat) (lt : j < D) :
    Call i H (program n a k 0 j) t t true (bits ((N).time j)) :=
  run s room i _ _ _ (by rw [time n a _ _ lt,Nat.zero_mul,Nat.zero_add])

theorem place_run (j : Nat) (lt : j < D+2) :
    Call i H (program n a k 1 j) t t true (bits ((N).place j)) :=
  run s room i _ _ _ (by rw [place n a _ _ lt,Nat.one_mul])

theorem tag_run (b : Branch) :
    Call i H (program n a k 2 (2+(branches.encode b).val)) t t true (bits ((N).tag b)) :=
  run s room i _ _ _ (tag n a _ b)

theorem cell_run (x : Cell n a) :
    Call i H (program n a k 2 (5+((cells n a).encode x).val)) t t true (bits ((N).cell x)) :=
  run s room i _ _ _ (cellId _ x)

end ATL.Complexity.HardAtom
