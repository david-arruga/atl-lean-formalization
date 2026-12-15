import ATL.Complexity.TapeSweep

/-! Translate integer-tape paths without changing time. A leading blank
in the list representation can therefore stand for the real cell at -1. -/
namespace ATL.Complexity.TapeShift
open Encoding TickPath TapeView

variable {n a : Nat} {M : Machine n a} {x y : Config n a} {t : Nat}

def shift (z : Int) (x : Config n a) : Config n a :=
  ⟨x.control,x.head-z,fun i => x.tape (i+z)⟩

theorem commute (M : Machine n a) (x : Config n a) (z : Int) :
    M.tick (shift z x) = shift z (M.tick x) := by
  simp only [Machine.tick,shift,Int.sub_add_cancel]
  split
  · rfl
  · congr 1
    · dsimp only; omega
    · funext i
      simp only [show i = x.head-z ↔ i+z = x.head by omega]

theorem translate (z : Int) (h : Path M x t y) :
    Path M (shift z x) t (shift z y) := by
  induction h with
  | refl => exact .refl _
  | cons live _ ih =>
    refine Path.cons ?_ ?_
    · exact live
    rw [commute]
    exact ih

theorem unpad (w : Word) (i : Int) :
    tape (.blank :: (raw a w ++ [.blank])) (i+1) = Machine.initialTape w i := by
  rw [← TapeSweep.pad]
  unfold tape
  by_cases h : i < 0
  · rw [if_pos h]
    split
    · rfl
    · rw [show (i+1).toNat = 0 by omega]; rfl
  · rw [if_neg h,if_neg (by omega),show (i+1).toNat = i.toNat+1 by omega]
    rfl

theorem cursor (p : Fin n) (u w : Word) :
    shift 1 (view p ((raw a u).reverse ++ [.blank]) (raw a w ++ [.blank])) =
      ⟨p,u.length,Machine.initialTape (u ++ w)⟩ := by
  have eq : ((raw a u).reverse ++ [Symbol.blank]).reverse ++ (raw a w ++ [Symbol.blank]) =
      Symbol.blank :: (raw a (u ++ w) ++ [Symbol.blank]) := by simp [raw]
  simp only [shift,view,eq,unpad,List.length_append,List.length_reverse,List.length_cons,
    List.length_nil,Int.natCast_add]
  simp [raw]

end ATL.Complexity.TapeShift
