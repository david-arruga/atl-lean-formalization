import ATL.Encoding.ArrivalMeasureTime

/-! A single varying menu already has quadratic unary payload. Its
lengths are one through m, with a single terminator per profile. -/
namespace ATL.Encoding.Listed.Forward.Measure
open Slices

def one (n : Nat) : GameInput where
  players := ⟨1,by decide⟩
  states := ⟨1,by decide⟩
  atoms := ⟨1,by decide⟩
  start := 0
  rows _ := {
    labels := #v[true]
    menus := fun _ => ⟨n+1,by omega⟩
    next := fun _ => 0 }
  formula := .atom 0

def series (n : Nat) := (List.finRange n).flatMap fun i => [putHeader i.val []]

theorem triangle (n : Nat) : 2*ActionBits.size (series n) = n*(n+1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [series,List.finRange_succ_last,List.flatMap_append]
    simp only [ActionBits.size,List.map_append,List.sum_append,List.flatMap_cons,
      List.flatMap_nil,List.append_nil,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      Fin.val_castSucc,Fin.val_last,putHeader_length,List.length_nil,List.flatMap_map] at *
    unfold series at ih
    rw [Nat.succ_mul n,Nat.mul_succ n (n+1)]
    omega

theorem payload (d : Menus 1) :
    2*ActionBits.size (ActionBits.store d) = (d 0).val*((d 0).val+1) := by
  rw [← Generate.words]
  exact triangle _

theorem count (n : Nat) : (one n).game.transitionCount = n+1 := by
  rw [GameBounds.count_eq]
  change ((List.finRange 1).map _).sum = _
  rw [List.finRange_succ]
  change 1*(n+1)+0 = _
  omega

end ATL.Encoding.Listed.Forward.Measure
