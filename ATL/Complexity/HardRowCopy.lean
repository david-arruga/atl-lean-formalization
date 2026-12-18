import ATL.Complexity.HardRowBank

/-! Copy the outer index and later restore cleared registers by
extensional equality of the digit regions and their complement. -/
namespace ATL.Complexity.HardRowCopy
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

def program := PreservingAdd.program 2 1 4

theorem run (s : RowState c k w t j x 0) :
    ∃ u, Call I G program t u true [] ∧ RowState c k w u j x x ∧ Change c 6 w t u := by
  obtain ⟨ds,len,stored,val⟩ := s.outer
  have p : PreservingAdd.Positions 8 5 6 3 7 :=
    ⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩
  have data : PreservingAdd.Triple c 8 5 6 3 w t ds
      (Multiply.cleared c w) (Multiply.cleared c w) :=
    ⟨⟨s.valid,len,List.length_replicate,stored,RootTarget.zero_slot s.copy⟩,
      List.length_replicate,(sources s.bank.ready).2.2.2⟩
  obtain ⟨u,go,after,F⟩ := PreservingAdd.copy I p data
  exact ⟨u,quiet go,copyState s after.valid F ⟨ds,len,after.target,val⟩,F⟩

theorem agree {r q : Nat} (old : Read c w t r 0) (new : Read c w u r 0)
    (inside : ¬ Transfer.Outside (offset c r w) W q) : u q = t q :=
  PreservingAdd.agree_digits (RootTarget.zero_slot old) (RootTarget.zero_slot new)
    (by rwa [Multiply.cleared,List.length_replicate])

theorem restored (old : RowState c k w t 0 x 0) (new : RowState c k w u 0 x 0)
    (F : Frame c w t u) : u = t := by
  funext q
  by_cases a : Transfer.Outside H W q
  · by_cases b : Transfer.Outside B W q
    · exact F q a b
    · exact agree old.copy new.copy b
  · exact agree old.bank.index new.bank.index a

theorem clear (s : RowState c k w t j x y) :
    ∃ u, Call I G RootLoop.clear.farther.farther t u true [] ∧
      RowState c k w u 0 x y ∧ Change c 4 w t u := by
  let v := RegisterLoop.cleared c 4 w t
  have val := RegisterLoop.cleared_valid s.valid (by decide : 4 < 8)
  obtain ⟨ds,len,stored,_⟩ := s.bank.index
  have F : Change c 4 w t v := write len stored (List.length_replicate.trans len.symm)
  have reset := RootLoop.clearing s.bank.valid
  have home := farther (s.valid.neighbours 5 (by decide)) (val.neighbours 5 (by decide)) reset
  have bank := HardRange.replace s.bank (xs := Multiply.cleared c w) List.length_replicate
  rw [Multiply.cleared,Transfer.zeros] at bank
  exact ⟨v,farther (s.valid.neighbours 6 (by decide)) (val.neighbours 6 (by decide)) home,
    ⟨bank,val,keep F (by decide) s.outer,keep F (by decide) s.copy⟩,F⟩

end ATL.Complexity.HardRowCopy
