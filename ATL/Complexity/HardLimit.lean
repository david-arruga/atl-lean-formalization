import ATL.Complexity.HardLiveAtom

/-! Compare the live index with d+z. Materialize the limit in slot
three, test by reversible subtraction, then clear the limit. -/
namespace ATL.Complexity.HardLimit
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

def compare (k : Nat) := TimeBoundary.addReference 2 (5-work k) 1 (call false 1)
def erase := RegisterLoop.untilTrue (InputLookup.step 2)
def test (k z : Nat) :=
  Control.branch (HardAtomMarker.shift k 1 z).farther fun _ =>
    Control.branch (compare k) fun result =>
      Control.branch erase fun _ => pureFlag result

variable (s : Bank c k w t j) (i : Position w)
include s

theorem compare_run (len : xs.length = W) :
    Exec i (offset c 0 w) A (compare k) (layout L xs t) (layout L xs t)
      (decide (j = value xs)) := by
  obtain ⟨ds,sz,stored,eq⟩ := s.index
  have ht := (positions k).2.tmpLeft
  have p : PreservingAdd.Positions 6 3 (work k) 4 5 :=
    ⟨⟨(positions k).2.tmpTarget.symm,by decide,by omega,by decide⟩,
      by decide,by omega,by decide⟩
  have F := HardAtomBank.frame s.ready len
  have data : PreservingAdd.Triple c 6 3 (work k) 4 w (layout L xs t) xs
      (Multiply.cleared c w) ds :=
    ⟨⟨s.valid.replace ⟨3,by decide⟩ xs len,len,List.length_replicate,
      stores_of_agreement _ _ _ t (fun _ _ _ => rfl),
      F.other p.distinct.symm p.distinct.symm List.length_replicate
        (sources s.ready).2.2.1⟩,sz,F.other p.tmpSource p.tmpSource sz stored⟩
  rw [← eq,← Nat.zero_add (value xs)]
  apply TimeBoundary.reference_run i p data
  · rw [Nat.zero_add,← len]
    exact fits xs
  · intro u ts mid
    have run := slot_call (i := i) false mid.valid p.tmpLeft p.home mid.tmpWidth mid.tmp
      (show offset c 0 w ≤ H by unfold offset; omega)
    have old : layout H ts u = u := mid.tmp
    have e : flag false ts = decide (value ts = 0) := by
      apply Bool.eq_iff_iff.mpr
      rw [zero_iff,decide_eq_true_eq]
    unfold updated at run
    rw [test_digits,old,e] at run
    exact run

theorem check (z : Nat) (fit : D+z < 2^W) :
    Call i A (test k z) t t (decide (j = D+z)) [] := by
  obtain ⟨ds,f,len,val,run⟩ := shift_run s.ready i (xs := Multiply.cleared c w)
    List.length_replicate 1 z (by simpa [Multiply.cleared,Transfer.zeros] using fit)
  rw [Multiply.cleared,Transfer.zeros,Nat.zero_add,Nat.one_mul] at val
  rw [show layout L (Multiply.cleared c w) t = t from (sources s.ready).2.2.2] at run
  have v := s.valid.replace ⟨3,by decide⟩ ds len
  have start := farther (s.valid.neighbours 4 (by decide)) (v.neighbours 4 (by decide)) (quiet run)
  have mid := compare_run s i len
  rw [val] at mid
  have stored : Stores (layout L ds t) L ds :=
    stores_of_agreement _ _ _ _ (fun _ _ _ => rfl)
  have clear := (ClaimInit.countdown i (by decide : 3 < 5) (by decide) v len stored).execution
  rw [RegisterLoop.cleared,RegisterLoop.overwrite _ _ _ _ (len.trans List.length_replicate.symm),
    show layout L (List.replicate W false) t = t from (sources s.ready).2.2.2] at clear
  exact branch (fun _ => Control.branch (compare k) fun b =>
    Control.branch erase fun _ => pureFlag b) start
    (branch (fun b => Control.branch erase fun _ => pureFlag b) (quiet mid)
      (branch (fun _ => pureFlag _) (quiet clear) (quiet (pure_exec _ (Nat.le_refl _)))))

end ATL.Complexity.HardLimit
