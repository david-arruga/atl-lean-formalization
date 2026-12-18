import ATL.Complexity.HardHalf

/-! Slot four counts address bits, five is the input index, six is a
destructive copy of that index. Marker seven is home. -/
namespace ATL.Complexity.HardRowBank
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

structure RowState (c k : Nat) (w : Word) (t : Tape) (j x y : Nat) : Prop where
  bank : Bank c k w t j
  valid : Valid c 8 w t
  outer : Read c w t 5 x
  copy : Read c w t 6 y

abbrev Change (c r : Nat) (w : Word) (t u : Tape) := Transfer.Unchanged c r r w t u
abbrev Frame (c : Nat) (w : Word) (t u : Tape) := Transfer.Unchanged c 4 6 w t u

theorem keep {r l : Nat} (F : Change c r w t u) (ne : l ≠ r) (s : Read c w t l x) :
    Read c w u l x := by
  obtain ⟨ds,len,stored,val⟩ := s
  exact ⟨ds,len,F.other ne ne len stored,val⟩

theorem write {r : Nat} {ds : Word} (len : xs.length = W)
    (stored : Stores t (offset c r w) xs) (size : ds.length = xs.length) :
    Change c r w t (layout (offset c r w) ds t) :=
  fun _ h _ => Transfer.outside_write stored size (by rwa [len])

theorem upper {r : Nat} (s : Bank c k w t j) (valid : Valid c 8 w u)
    (hr : 4 < r) (F : Change c r w t u) : Bank c k w u j := by
  have v6 : Valid c 6 w u := fun l h => valid l (by omega)
  have le : H ≤ offset c r w := Nat.add_le_add_left
    (Nat.mul_le_mul_right _ (by omega : 4 ≤ r)) _
  exact ⟨HardRange.below s.ready v6 (fun q h => F q (.inl (by omega)) (.inl (by omega))),
    v6,keep F (by omega) s.index⟩

theorem copyState {z : Nat} (s : RowState c k w t j x y) (valid : Valid c 8 w u)
    (F : Change c 6 w t u) (read : Read c w u 6 z) : RowState c k w u j x z :=
  ⟨upper s.bank valid (by decide : 4 < 6) F,valid,keep F (by decide) s.outer,read⟩

theorem pop (s : RowState c k w t j x y) :
    ∃ u, Call I G HardHalf.pop t u (y.testBit 0) [] ∧
      RowState c k w u j x (y/2) ∧ Change c 6 w t u := by
  obtain ⟨ds,len,stored,val⟩ := s.copy
  have run := HardHalf.run I s.valid len stored
  rw [HardHalf.low,val] at run
  have sz := HardHalf.length ds
  have F := write len stored sz
  have next := s.valid.replace ⟨6,by decide⟩ _ (sz.trans len)
  exact ⟨_,quiet run,copyState s next F
    ⟨_,sz.trans len,stores_of_agreement _ _ _ t (fun _ _ _ => rfl),
      by rw [HardHalf.quotient,val]⟩,F⟩

theorem lower (s : RowState c k w t j x y) {R : Routine} {f : Bool}
    (run : Call I A R t t f xs) : Call I G R.farther.farther t t f xs :=
  farther (s.valid.neighbours 6 (by decide)) (s.valid.neighbours 6 (by decide))
    (farther (s.valid.neighbours 5 (by decide)) (s.valid.neighbours 5 (by decide)) run)

end ATL.Complexity.HardRowBank
