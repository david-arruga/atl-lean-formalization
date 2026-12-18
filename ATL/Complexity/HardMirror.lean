import ATL.Complexity.HardSeedMachine

/-! Temporarily copy the outer counter into the inner one. This makes
the indexed atom and limit routines available for either loop variable. -/
namespace ATL.Complexity.HardMirror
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

def copy := PreservingAdd.program 2 3 4
def useIndex (R : Routine) :=
  Control.branch copy fun _ => Control.branch R.farther.farther fun b =>
    Control.branch RootLoop.clear.farther.farther fun _ => pureFlag b

theorem load (s : RowState c k w t 0 x 0) :
    ∃ u, Call I G copy t u true [] ∧ RowState c k w u x x 0 ∧ Change c 4 w t u := by
  obtain ⟨ds,len,stored,val⟩ := s.outer
  have p : PreservingAdd.Positions 8 5 4 3 7 :=
    ⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩
  have data : PreservingAdd.Triple c 8 5 4 3 w t ds
      (Multiply.cleared c w) (Multiply.cleared c w) :=
    ⟨⟨s.valid,len,List.length_replicate,stored,RootTarget.zero_slot s.bank.index⟩,
      List.length_replicate,(sources s.bank.ready).2.2.2⟩
  obtain ⟨u,go,after,F⟩ := PreservingAdd.copy I p data
  have v6 : Valid c 6 w u := fun l h => after.valid l (by omega)
  have old := HardRange.below s.bank.ready v6
    (fun q h => F q (.inl (by omega)) (.inl (by omega)))
  exact ⟨u,quiet go,⟨⟨old,v6,ds,len,after.target,val⟩,after.valid,
    keep F (by decide) s.outer,keep F (by decide) s.copy⟩,F⟩

theorem run {R : Routine} {f : Bool} (s : RowState c k w t 0 x 0)
    (action : ∀ u, Bank c k w u x → Call I A R u u f xs) :
    Call I G (useIndex R) t t f xs := by
  obtain ⟨u,start,mid,F⟩ := load s
  obtain ⟨v,clear,last,E⟩ := HardRowCopy.clear mid
  have eq := HardRowCopy.restored s last (fun q a _ => (E q a a).trans (F q a a))
  subst v
  have restore := branch (fun _ => pureFlag f) clear (quiet (pure_exec f (Nat.le_refl _)))
  have body := branch (fun b => Control.branch RootLoop.clear.farther.farther
    (fun _ => pureFlag b)) (lower mid (action u mid.bank)) restore
  rw [List.append_nil,List.append_nil] at body
  exact branch (xs := []) (fun _ => Control.branch R.farther.farther fun b =>
    Control.branch RootLoop.clear.farther.farther fun _ => pureFlag b) start body

def equal := TimeBoundary.addReference 2 4 3 (call false 3)

theorem equal_run (s : RowState c k w t j x 0) :
    Call I G equal t t (decide (j = x)) [] := by
  obtain ⟨ys,ly,sy,vy⟩ := s.outer
  obtain ⟨ds,len,stored,val⟩ := s.bank.index
  have p : PreservingAdd.Positions 8 5 3 4 7 :=
    ⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩
  have data : PreservingAdd.Triple c 8 5 3 4 w t ys (Multiply.cleared c w) ds :=
    ⟨⟨s.valid,ly,List.length_replicate,sy,(sources s.bank.ready).2.2.2⟩,len,stored⟩
  rw [← val,← vy,← Nat.zero_add (value ys)]
  apply quiet (lo := offset c 0 w)
  apply TimeBoundary.reference_run I p data
  · rw [Nat.zero_add,← ly]
    exact fits ys
  · intro u ts mid
    have test := slot_call (i := I) false mid.valid p.tmpLeft p.home mid.tmpWidth mid.tmp
      (show offset c 0 w ≤ H by unfold offset; omega)
    have old : layout H ts u = u := mid.tmp
    have e : flag false ts = decide (value ts = 0) := by
      apply Bool.eq_iff_iff.mpr
      rw [zero_iff,decide_eq_true_eq]
    rw [updated,test_digits,old,e] at test
    exact test

end ATL.Complexity.HardMirror
