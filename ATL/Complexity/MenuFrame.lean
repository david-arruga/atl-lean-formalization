import ATL.Complexity.FrameEntry
import ATL.Complexity.RowFields

/-! Enter the frame directly from the first menu. Only the player
header and cursor position are required. No prior menu check is assumed. -/
namespace ATL.Complexity.MenuFrame
open Encoding Block DecisionSeq DecisionLink MenuPadding FrameEntry MenuCall

abbrev count := follow addPair (CountControl.machine true)
abbrev machine := follow count build

def cost (n : Nat) := 4*n+6+RowFields.delay (n+2)+(2*n+7)

theorem quadratic (n : Nat) : cost n ≤ 6*(n+4)^2 := by
  simp only [cost,RowFields.delay,Nat.pow_two,Nat.mul_add,Nat.add_mul]
  omega

variable {k : Positive} {u : Word}

theorem reader (h : ∃ g, u = positive.bits k ++ g) (w : Word) :
    TapeReader.Reads (CountControl.machine true) (extend u ++ w) (extend u).length
      (RowFields.menus k.val w) (RowFields.delay ((u ++ w).length+2)) := by
  obtain ⟨g,rfl⟩ := h
  have a := RowFields.directory k (g ++ [false,false]) w
  simpa only [extend,List.append_assoc,List.length_append,show [false,false].length = 2 from rfl,
    Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using a

theorem reject (h : ∃ g, u = positive.bits k ++ g) {w : Word}
    (bad : RowFields.menus k.val w = none) :
    ∃ t ≤ cost (u ++ w).length, ∃ j v,
      Call machine u.length (Machine.initialTape (u ++ w)) t false j v := by
  have a := reader h w
  rw [bad] at a
  obtain ⟨t,le,j,v,p⟩ := a
  exact ⟨_,by unfold cost; rw [List.length_append] at *; omega,j,v,
    fail build (pass (padded u w) p)⟩

theorem accept (h : ∃ g, u = positive.bits k ++ g) (d : Menus k.val) (w : Word) :
    let s := u ++ (bits d ++ w)
    ∃ t ≤ cost s.length, Call machine u.length (Machine.initialTape s) t true
      (pos (context u) d+1) (prepared u d w) := by
  have a := reader h (bits d ++ w)
  rw [(RowFields.menus_iff ..).mpr (show ∃ e : Menus k.val, bits d ++ w =
    (positive.seq k.val).bits e ++ w from ⟨d,rfl⟩)] at a
  obtain ⟨_,_,t,le,p⟩ := a
  rw [← List.append_assoc,List.length_append,Nat.add_sub_cancel] at p
  have x := enter u d w
  have c := padded u (bits d ++ w)
  rw [← List.append_assoc (extend u)] at c
  have result := pass (pass c p) x
  exact ⟨_,by unfold cost; simp only [List.length_append] at *; omega,result⟩

end ATL.Complexity.MenuFrame
