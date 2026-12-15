import ATL.Complexity.FieldDirectory

/-! Compact the stream onto the auxiliary track from the start
of the table. The first free cell always precedes the next cut. -/
namespace ATL.Complexity.HitPrefix
open Encoding FieldCell FieldDirectory FieldPlan

variable (d : FieldDirectory.Row) (bs : Word)
def layer : Layer := fun j =>
  ⟨tag d j,if d.clock = true ∧ j = (finish d : Int)+d.width then some true else if j < d.start then none else bs[(j-d.start).toNat]?,none⟩

def slot : Int := (d.start : Int)+bs.length

theorem window {q i : Nat} (width : d.width = indexWidth q) (h : i < d.count) :
    Window q (addr d i) (layer d bs) := by
  have e : edge (addr d i) q = addr d (i+1) := by rw [edge,stride,width]
  refine ⟨atStart d h,?_,?_,rfl,rfl⟩
  · rw [e]
    change tag _ _ ≠ _
    rw [FieldDirectory.next d h]
    split <;> exact nofun
  · rw [e]
    exact inside d h

theorem full (j : Int) (lo : d.start ≤ j) (hi : j < slot d bs) :
    (layer d bs j).out.isSome = true := by
  have l : (j-d.start).toNat < bs.length := by unfold slot at hi; omega
  simp only [layer,if_neg (show ¬ j < d.start by omega),List.getElem?_eq_getElem l]
  split <;> rfl

theorem vacant (le : slot d bs ≤ finish d) : (layer d bs (slot d bs)).out = none := by
  have e : (slot d bs-d.start).toNat = bs.length := by unfold slot; omega
  have := d.wide
  simp [layer,e,show slot d bs ≠ (finish d : Int)+d.width by omega,show ¬ slot d bs < d.start by unfold slot; omega]

theorem update (b : Bool) (le : slot d bs ≤ finish d) :
    layer d (bs ++ [b]) (slot d bs) = {(layer d bs (slot d bs)) with out := some b} := by
  have e : (slot d bs-d.start).toNat = bs.length := by unfold slot; omega
  have := d.wide
  simp [layer,e,show slot d bs ≠ (finish d : Int)+d.width by omega,show ¬ slot d bs < d.start by unfold slot; omega]

theorem elsewhere (b : Bool) (j : Int) (h : j ≠ slot d bs) :
    layer d (bs ++ [b]) j = layer d bs j := by
  simp only [layer,Aux.mk.injEq,true_and,and_true]
  split
  · rfl
  · split
    · rfl
    rw [List.getElem?_append]
    split
    · rfl
    · have l : bs.length < (j-d.start).toNat := by unfold slot at h; omega
      rw [List.getElem?_eq_none (by simp; omega),List.getElem?_eq_none (by omega)]

end ATL.Complexity.HitPrefix
