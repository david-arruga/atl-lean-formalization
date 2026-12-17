import ATL.Complexity.SATDirectionAll

/-! Compare a generated continuation at the pinned temporal source
with a retained slot. The retained copy may be an explicit X. -/
namespace ATL.Complexity.SATDirectionCompare
open Encoding SATCanvas SATSlotSite SATSlotCoverage SATRegisterTape SATVirtual
open SATSlotLogic SATPins SATQueryCell SATRankOrder DecisionLink

def pin (i : Nat) := update empty .left (some i)
def compareAt (g : Bool) := TrackProduct.lift SATChildView.view
  (SATQueryTape.lift (trial .step (kind g)).2)
def test := SATDirectionChoice.select (compareAt false) (compareAt true)
  (parent (SATSlotRead.enabled true)).2
def cost (n : Nat) := 1+SATLocalRead.price n+(SATEntryTest.bound n+2*n+9)

variable (x : FormulaInput) (a b : Ink) (i l : Nat)
local notation "B" => List.length (encodeFormula x)
local notation "s" => tape x a b (pin i)

theorem check (pos : 0 < x.players) (valid : Valid x ⟨i,.step⟩)
    (g : Bool) (h : active x l g = true) :
    ∃ t ≤ cost B, Call test l s t (!(word x i true == word x l g)) l s := by
  obtain ⟨m,ok⟩ := legal x l g h
  have atL := marked x l m
  have bit : active x l true = g := by
    cases g
    · cases z : active x l true
      · rfl
      · rw [exclusive x l z] at h; contradiction
    · exact h
  obtain ⟨_,le,p⟩ := SATSlotRead.detect x a l true atL
  rw [bit] at p
  obtain ⟨_,ht,q⟩ := SATQueryCell.compare (p := pin i) pos valid rfl rfl (kind g) atL ok
  have z := TrackProduct.call SATChildView.view (SATLocalRead.home x a) (SATQueryTape.call x b q)
  have w := SATChildQueries.parent (SATQueryTape.stack x b (pin i)) p
  cases g
  · exact ⟨_,Nat.add_le_add le ht,SATDirectionChoice.no _ _ w z⟩
  · exact ⟨_,Nat.add_le_add le ht,SATDirectionChoice.yes _ _ w z⟩

end ATL.Complexity.SATDirectionCompare
