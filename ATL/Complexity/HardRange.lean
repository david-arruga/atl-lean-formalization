import ATL.Complexity.HardLimit

/-! Increasing traversal of the time or address field, with exact
restoration at the excluded endpoint. The cursor need not be at zero. -/
namespace ATL.Complexity.HardRange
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

theorem below (s : ClockPower.Ready c k w t) (v : Valid c 6 w u)
    (same : ∀ x < H, u x = t x) : ClockPower.Ready c k w u := by
  have keep {r : Nat} {ds : Word} (lt : r < 4) (len : ds.length = W)
      (stored : Stores t (offset c r w) ds) : Stores u (offset c r w) ds := by
    have le : offset c r w + W + 2 ≤ H := by
      rw [← stride]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ lt) _
    apply stores_of_agreement _ _ _ t
    intro x _ hi
    rw [same x (by omega)]
    exact congrFun stored.symm x
  obtain ⟨ds,bs,data,px,py⟩ := s.registers
  obtain ⟨p,q⟩ := positions k
  refine ⟨?_,ds,bs,⟨⟨⟨fun r h => v r (by omega),data.add.sourceWidth,data.add.targetWidth,
    keep q.source data.add.sourceWidth data.add.source,
    keep p.tmpLeft data.add.targetWidth data.add.target⟩,data.add.tmpWidth,
    keep p.target data.add.tmpWidth data.add.tmp⟩,data.len,keep p.source data.len data.counter⟩,px,py⟩
  intro x hx
  rw [same x (by unfold offset; omega)]
  exact s.length_cells x hx

theorem replace (s : Bank c k w t j) (len : xs.length = W) :
    Bank c k w (layout H xs t) (value xs) := by
  have v := s.valid.replace ⟨4,by decide⟩ xs len
  exact ⟨below s.ready v (fun x hx => BinaryCounter.frame _ _ _ _ (.inl hx)),v,
    xs,len,stores_of_agreement _ _ _ t (fun _ _ _ => rfl),rfl⟩

def loop (k z : Nat) (R : Routine) := RootLoop.walk R (HardLimit.test k z)

variable {z : Nat} {R : Routine} {fields : Nat → Word} {i : Position w}
variable (fit : (span k w.length)+z < 2^(widthAt c w))
    (emit : ∀ j < (span k w.length)+z, ∀ t, Bank c k w t j → Call i (offset c 5 w) R t t true (fields j))
include fit emit

theorem advance (s : Bank c k w t j) (lt : j < D+z) :
    ∃ v, Call i A (RootLoop.each R (HardLimit.test k z)) t v
      (decide (j+1 = D+z)) (fields j) ∧ Bank c k w v (j+1) ∧ RootLoop.Frame c w t v := by
  obtain ⟨ds,len,stored,val⟩ := s.index
  have ok : flag true ds = false := by
    cases e : flag true ds with
    | false => rfl
    | true =>
      have bad := (overflow_iff ds).mp e
      rw [len,val] at bad
      omega
  have inc := slot_call (i := i) true s.valid (by decide : 4 < 5)
    (by decide) len stored (show offset c 0 w ≤ H by unfold offset; omega)
  rw [ok] at inc
  have mid := replace s ((width true ds).trans len)
  rw [succ_of_no_overflow ds ok,val] at mid
  have run := branch (fun _ => Control.branch (call true 1) (fun _ => HardLimit.test k z))
    (emit j lt t s) (branch (fun _ => HardLimit.test k z) (quiet inc)
      (HardLimit.check mid i z fit))
  simp only [List.append_nil] at run
  exact ⟨_,run,mid,fun _ away _ => Transfer.outside_write stored (width true ds) (by rwa [len])⟩

theorem suffix (s : Bank c k w t j) (lt : j < D+z) :
    ∃ v, Call i A (RegisterLoop.untilTrue (RootLoop.each R (HardLimit.test k z)))
      t v true ((List.range' j (D+z-j)).flatMap fields) ∧
      Bank c k w v (D+z) ∧ RootLoop.Frame c w t v := by
  induction rem : D+z-j using Nat.strongRecOn generalizing t j with
  | ind r ih =>
    obtain ⟨v,run,mid,F⟩ := advance fit emit s lt
    rw [show r = (D+z-(j+1))+1 by omega,List.range'_succ,List.flatMap_cons]
    by_cases hit : j+1 = D+z
    · rw [decide_eq_true hit] at run
      rw [show D+z-(j+1) = 0 by omega,List.range'_zero,List.flatMap_nil,List.append_nil]
      rw [hit] at mid
      exact ⟨v,last run,mid,F⟩
    · rw [decide_eq_false hit] at run
      obtain ⟨v',tail,done,G⟩ := ih (D+z-(j+1)) (by omega) mid (by omega) rfl
      exact ⟨v',more run tail,done,fun x a b => (G x a b).trans (F x a b)⟩

theorem run (s : Bank c k w t 0) :
    Call i A (loop k z R) t t true ((List.range (D+z)).flatMap fields) := by
  obtain ⟨v,body,done,F⟩ := suffix fit emit s (by unfold span; omega)
  obtain ⟨ds,len,stored,_⟩ := done.index
  have reset := (ClaimInit.countdown i (by decide : 4 < 5) (by decide)
    done.valid len stored).execution
  have eq : RegisterLoop.cleared c 4 w v = t := by
    funext x
    have old := RootTarget.zero_slot s.index
    by_cases out : Transfer.Outside H W x
    · exact (Transfer.outside_write stored (List.length_replicate.trans len.symm)
        (by rwa [len])).trans (F x out out)
    · exact PreservingAdd.agree_digits old (RegisterLoop.cleared_target _ _ _ _)
        (by rwa [Multiply.cleared,List.length_replicate])
  rw [eq] at reset
  have full := branch (fun _ => RootLoop.clear) body (quiet reset)
  rw [List.append_nil,Nat.sub_zero,← List.range_eq_range'] at full
  exact full

end ATL.Complexity.HardRange
