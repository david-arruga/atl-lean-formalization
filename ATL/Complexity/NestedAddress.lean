import ATL.Complexity.RootLoop
import ATL.Complexity.HardAtomPrint

/-! Move the selected outer address to slot five, iterate a second
address in slot four, and restore the original tape. The extra marker
lets the inner loop compare the addresses without changing either. -/
namespace ATL.Complexity.NestedAddress
open Transducer Adjacent BinaryCounter RegisterMove RegisterAccess RegisterBranch
open ClaimGame ClaimGame.Stream LiveTarget OutputLoop Encoding
variable {n a k c m j : Nat} {w : Word} {t u : Tape}
local notation "D" => deadline k w.length
local notation "W" => widthAt c w
local notation "I" => (0 : Position w)
local notation "G" => offset c 4 w
local notation "J" => offset c 5 w
local notation "P" => offset c 6 w

structure Saved (c k : Nat) (w : Word) (t : Tape) (j m : Nat) : Prop where
  bank : Bank c k w t j
  valid : Valid c 7 w t
  outer : ∃ ds, ds.length = widthAt c w ∧ Stores t (offset c 5 w) ds ∧ value ds = m

def check := TimeBoundary.compare 2 3 1

theorem equal (h : Saved c k w t j m) :
    Call I P check t t (decide (m = j)) [] := by
  obtain ⟨xs,len,left,e⟩ := h.bank.address
  obtain ⟨ys,sz,right,f⟩ := h.outer
  have pos : PreservingAdd.Positions 7 4 3 5 6 :=
    ⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩
  have data : PreservingAdd.Triple c 7 4 3 5 w t xs (Multiply.cleared c w) ys :=
    ⟨⟨h.valid,len,List.length_replicate,left,h.bank.ready.counters.scratch⟩,sz,right⟩
  have test := TimeBoundary.equal_run I pos data
  rw [e,f] at test
  exact quiet test

theorem below (s : Bank c k w t j) (valid : Valid c 7 w u)
    (fr : Transfer.Unchanged c 4 5 w t u) :
    ClaimInit.Ready c k w u 0 0 := by
  apply RootLoop.ready_below s.ready (fun x hx => valid x (by omega))
  intro x hx
  exact fr x (.inl (Nat.le_of_lt hx)) (.inl (by unfold offset at *; omega))

def save := Transfer.program 2 1
def restore := Transfer.program 1 2

theorem save_run (s : Saved c k w t m 0) :
    ∃ u, Call I P save t u true [] ∧ Saved c k w u 0 m ∧ Transfer.Unchanged c 4 5 w t u := by
  obtain ⟨xs,len,old,e⟩ := s.bank.address
  obtain ⟨ys,sz,empty,f⟩ := s.outer
  have fit := BinaryCounter.fits xs
  rw [len] at fit
  have data : Transfer.Data c 7 4 5 w t xs ys := ⟨s.valid,len,sz,old,empty⟩
  obtain ⟨v,zs,run,mid,val,fr⟩ := Transfer.exact_sum I
    (show Transfer.Slots 7 4 5 6 from ⟨by decide,by decide,by decide,by decide⟩) data (by omega)
  exact ⟨v,quiet run,⟨⟨below s.bank mid.valid fr,fun x hx => mid.valid x (by omega),
    _,mid.sourceWidth,mid.source,Transfer.zeros _⟩,mid.valid,
    _,mid.targetWidth,mid.target,by omega⟩,fr⟩

theorem restore_run (s : Saved c k w t m 0) (h : Saved c k w u 0 m)
    (fr : Transfer.Unchanged c 4 5 w t u) : Call I P restore u t true [] := by
  obtain ⟨xs,len,old,e⟩ := h.outer
  obtain ⟨ys,sz,empty,f⟩ := h.bank.address
  have fit := BinaryCounter.fits xs
  rw [len] at fit
  have data : Transfer.Data c 7 5 4 w u xs ys := ⟨h.valid,len,sz,old,empty⟩
  obtain ⟨v,zs,run,mid,val,back⟩ := Transfer.exact_sum I
    (show Transfer.Slots 7 5 4 6 from ⟨by decide,by decide,by decide,by decide⟩) data (by omega)
  have eq : v = t := by
    obtain ⟨ds,l,r,g⟩ := s.bank.address
    have same := PreservingAdd.unique_bits (l.trans mid.targetWidth.symm) (by omega)
    subst zs
    funext x
    by_cases out : Transfer.Outside G W x
    · by_cases off : Transfer.Outside J W x
      · exact (back x off out).trans (fr x out off)
      · exact PreservingAdd.agree_digits (RootTarget.zero_slot s.outer) mid.source
          (by rwa [Multiply.cleared,List.length_replicate])
    · exact PreservingAdd.agree_digits r mid.target (by rwa [l])
  rw [eq] at run
  exact quiet run

end ATL.Complexity.NestedAddress
