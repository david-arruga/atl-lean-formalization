import ATL.Complexity.HardRowProbe

/-! Emit one row per input bit followed by one blank row. The endmarker
stops iteration after its row. In particular the empty word emits one row. -/
namespace ATL.Complexity.HardRowLoop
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
variable {x y : Nat} {v : Tape}
local notation "B" => offset c 6 w
local notation "G" => offset c 7 w
local notation "I" => (0 : Position w)
open HardRowBank

def action : Option Bool → Routine
  | none => pureFlag true
  | some _ => Control.branch (call true 2) (fun _ => pureFlag false)

def each (R : Routine) :=
  Control.branch R (fun _ => HardRowProbe.probe action)

def clear := RegisterLoop.untilTrue (InputLookup.step 2)
def loop (R : Routine) :=
  Control.branch (RegisterLoop.untilTrue (each R)) (fun _ => clear)

theorem advance (s : RowState c k w t 0 x 0) (lt : x < w.length) (fit : w.length < 2^W) :
    ∃ u, Call I G (HardRowProbe.probe action) t u false [] ∧
      RowState c k w u 0 (x+1) 0 ∧ Change c 5 w t u := by
  obtain ⟨ds,len,stored,val⟩ := s.outer
  have ok : flag true ds = false := by
    cases e : flag true ds with
    | false => rfl
    | true =>
      have bad := (overflow_iff ds).mp e
      rw [len,val] at bad
      omega
  have inc := slot_call (i := I) true s.valid (by decide : 5 < 7)
    (by decide) len stored (Nat.le_refl _)
  rw [ok] at inc
  have valid := valid_update true s.valid (by decide : 5 < 8) len
  have F := write len stored (width true ds)
  have read : Read c w (updated true c 5 w ds t) 5 (x+1) :=
    ⟨_,(width true ds).trans len,stores_of_agreement _ _ _ t (fun _ _ _ => rfl),
      (succ_of_no_overflow ds ok).trans (congrArg Nat.succ val)⟩
  refine ⟨_,HardRowProbe.run s action ?_,
    ⟨upper s.bank valid (by decide : 4 < 5) F,valid,read,keep F (by decide) s.copy⟩,F⟩
  rw [List.getElem?_eq_getElem lt,action]
  exact branch (fun _ => pureFlag false) (quiet inc) (quiet (pure_exec false (Nat.le_refl _)))

variable {R : Routine} {fields : Nat → Word}
variable (fit : w.length < 2^(widthAt c w))
    (emit : ∀ l ≤ w.length, ∀ u, RowState c k w u 0 l 0 →
      Call (0 : Position w) (offset c 7 w) R u u true (fields l))
include fit emit

theorem suffix (s : RowState c k w t 0 x 0) (le : x ≤ w.length) :
    ∃ u, Call I G (RegisterLoop.untilTrue (each R)) t u true
      ((List.range' x (w.length+1-x)).flatMap fields) ∧
      RowState c k w u 0 w.length 0 ∧ Change c 5 w t u := by
  induction rem : w.length+1-x using Nat.strongRecOn generalizing t x with
  | ind r ih =>
    rw [show r = (w.length+1-(x+1))+1 by omega,List.range'_succ,List.flatMap_cons]
    have send := emit x le t s
    by_cases hit : x = w.length
    · have stop : Call I G (HardRowProbe.probe action) t t true [] := by
        apply HardRowProbe.run s
        rw [List.getElem?_eq_none (by omega),action]
        exact quiet (pure_exec true (Nat.le_refl _))
      have total := branch (fun _ => HardRowProbe.probe action) send stop
      rw [List.append_nil] at total
      rw [show w.length+1-(x+1) = 0 by omega,List.range'_zero,List.flatMap_nil,List.append_nil]
      subst x
      exact ⟨t,last total,s,fun _ _ _ => rfl⟩
    · obtain ⟨v,inc,mid,F⟩ := advance s (by omega) fit
      have total := branch (fun _ => HardRowProbe.probe action) send inc
      rw [List.append_nil] at total
      obtain ⟨z,tail,done,E⟩ := ih (w.length+1-(x+1)) (by omega) mid (by omega) rfl
      exact ⟨z,more total tail,done,fun q a b => (E q a b).trans (F q a b)⟩

theorem run (s : RowState c k w t 0 0 0) :
    Call I G (loop R) t t true ((List.range (w.length+1)).flatMap fields) := by
  obtain ⟨v,body,done,F⟩ := suffix fit emit s (Nat.zero_le _)
  obtain ⟨ds,len,stored,_⟩ := done.outer
  have reset := (ClaimInit.countdown I (by decide : 5 < 7)
    (by decide) done.valid len stored).execution
  have eq : RegisterLoop.cleared c 5 w v = t := by
    funext q
    by_cases out : Transfer.Outside A W q
    · exact (Transfer.outside_write stored (List.length_replicate.trans len.symm)
        (by rwa [len])).trans (F q out out)
    · exact HardRowCopy.agree s.outer
        ⟨_,List.length_replicate,RegisterLoop.cleared_target _ _ _ _,Transfer.zeros _⟩ out
  rw [eq] at reset
  have full := branch (fun _ => clear) body (quiet reset)
  rw [List.append_nil,Nat.sub_zero,← List.range_eq_range'] at full
  exact full

end ATL.Complexity.HardRowLoop
