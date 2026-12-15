import ATL.Complexity.FenceEntry

/-! No positioning advice for the truth vector. Its left boundary
is the first blank before the contiguous vector and word. -/
namespace ATL.Complexity.FenceLookup
open Encoding DecisionLink FieldCell FieldBoundary RegionPass FieldPlan TickPath DecisionSeq

abbrev machine := follow FenceEntry.machine (FieldLift.lift HitCall.machine)

variable {q : Nat} (w : Word) (r : Report q) (j : Nat) (a : Layer)

theorem seek (pos : 0 < j) (cap : j ≤ w.length) :
    Path FenceEntry.machine ⟨4,prior j-1,ready w r j a⟩ (j+q)
      ⟨5,HitField.top q,ready w r j a⟩ := by
  let k := HitField.top q
  have e : prior j = j-1 := rfl
  have l : k ≤ 0 := by unfold k HitField.top; omega
  have := width q j
  have g : Path FenceEntry.machine ⟨4,prior j-1,ready w r j a⟩ (prior j-1-(k-1)).toNat
      ⟨4,k-1,ready w r j a⟩ := by
    apply FieldMotion.descend _ _ (by omega) rfl
    intro i d u
    obtain ⟨b,h⟩ := dense w r j i (show k ≤ i by omega) (by omega) cap
    rw [plain _ _ _ _ _ (by omega) (by omega),h]
    simp +decide [FenceEntry.machine,unpack]
  have z : Path FenceEntry.machine ⟨4,k-1,ready w r j a⟩ 1 ⟨5,k,ready w r j a⟩ := by
    have cmd : FenceEntry.machine.transition 4 (ready w r j a (k-1)) =
        ⟨5,ready w r j a (k-1),.right⟩ := by
      rw [plain _ _ _ _ _ (by omega) (by omega),vacant]
      simp +decide [FenceEntry.machine,unpack]
    have p := InputCursor.unchanged rfl (show ready w r j a (k-1) = _ from rfl) cmd
    rw [show k-1+Motion.right.offset = k by simp [Motion.offset]] at p
    exact p
  rw [show j+q = (prior j-1-(k-1)).toNat+1 by unfold k HitField.top at *; omega]
  exact join g z

def cost (q j : Nat) := indexWidth q+1+(indexWidth q+1)+(j+q)

theorem enter (h : Window q j a) (pos : 0 < j) (cap : j ≤ w.length) :
    Call FenceEntry.machine j (base w r a) (cost q j) true (HitField.top q) (ready w r j a) :=
  ⟨_,join (join (FenceEntry.outward w r j a h) (FenceEntry.inward w r j a h))
    (seek w r j a pos cap),rfl⟩

theorem call (h : Window q j a) (pos : 0 < j) (cap : j ≤ w.length)
    (i : Fin q) (v : Word) (e : w.drop j = putIndex i v) :
    Call machine j (base w r a) (cost q j + HitCall.cost j i) (atS r i)
      (HitField.top q+i.val+1) (ready w r j a) :=
  pass (enter w r j a h pos cap) (FieldLift.call (both w r j a) (HitCall.call w r j i pos cap v e))

end ATL.Complexity.FenceLookup
