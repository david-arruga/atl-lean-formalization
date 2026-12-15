import ATL.Complexity.WideField
import ATL.Complexity.AlphabetLift
import ATL.Complexity.RowReader

/-! Relate the enlarged tape to a ready mixed-radix directory.
The gap after the headers includes the start field and any earlier rows. -/
namespace ATL.Complexity.WideLayout
open Encoding Block TapeView MenuSweep MenuLayout MenuCall FrameEntry FieldGap

def pack : WidthControl.Cell3 → D
  | .input b => if b then 1 else 0
  | .work i => if i == 0 then 2 else 3
  | .blank => 0

def data (g : Word) (ds : Digits) :=
  raw 3 g ++ [WidthPass.zero,MenuCarry.guardCell] ++ (marks ds).reverse

def codes (g : Word) (ds : Digits) := (data g ds).map pack

theorem safe (g : Word) (ds : Digits) : FieldPrep.safe (codes g ds) := by
  intro x h
  obtain ⟨y,_,rfl⟩ := List.mem_map.mp h
  cases y with
  | blank => decide
  | input b => cases b <;> decide
  | work i => simp only [pack]; split <;> decide

theorem marksSafe (ds : Digits) : VisitErase.Safe (marks ds) := by
  induction ds with
  | nil => simp [VisitErase.Safe,marks]
  | cons d ds ih =>
    obtain ⟨i,a⟩ := d
    intro x h
    simp only [marks,MenuCarry.digit,List.mem_append,List.mem_cons,CountControl.used,
      CountControl.units,List.mem_replicate,raw,List.mem_map] at h
    rcases h with (rfl | ⟨_,rfl⟩ | ⟨b,_,rfl⟩) | t
    · decide
    · decide
    · cases b <;> decide
    · exact ih x t

theorem unpack (g : Word) (ds : Digits) :
    (codes g ds).map showCell = (data g ds).map (GapTape.visible 5) := by
  rw [codes,List.map_map]
  apply List.map_congr_left
  intro x hx
  simp only [data,List.mem_append,List.mem_reverse] at hx
  rcases hx with (e | e) | e
  · obtain ⟨b,_,rfl⟩ := List.mem_map.mp e
    cases b <;> rfl
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at e
    rcases e with rfl | rfl <;> rfl
  · obtain ⟨ne,ns⟩ := marksSafe ds x e
    cases x with
    | blank => contradiction
    | input b => cases b <;> rfl
    | work i =>
      have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases this with rfl | rfl | rfl <;> first | rfl | contradiction

theorem window (a g : Word) (ds : Digits) (v w : Word) :
    AlphabetLift.up 5 (frame (context (a ++ g)) ds (BitSlot.window (v ++ w) w)) =
      FieldEntry.initial a (codes g ds) v w := by
  rw [frame,BitSlot.split_window,WidthReturn.suffixCells,← List.append_assoc,← List.cons_append,← List.append_assoc,TapeSplice.pad,AlphabetLift.window,FieldEntry.initial,unpack]
  have z : GapTape.visible 5 ∘ BitSlot.seen = showCell ∘ seen := by
    funext b; cases b <;> rfl
  simp only [context,data,FieldPrep.tail,raw,List.map_append,
    List.map_cons,List.map_nil,List.map_map,List.reverse_append,List.reverse_cons,
    List.reverse_reverse,List.append_assoc,z,
    ← List.cons_append, List.singleton_append]
  rfl

theorem addresses {k : Nat} (a g : Word) {ds : Digits} {d : Menus k} (h : Ready d ds) :
    FieldEntry.pos a (codes g ds) = pos (context (a ++ g)) d + 1 := by
  simp only [FieldEntry.pos,codes,data,pos,context,List.length_append,List.length_reverse,
    List.length_map,List.length_cons,List.length_nil,(bound h).2.2,raw]
  omega

theorem length {k : Nat} (a g : Word) {ds : Digits} {d : Menus k} (h : Ready d ds)
    (v w : Word) :
    WideField.length a (codes g ds) v w = ((a ++ g) ++ (bits d ++ (v ++ w))).length + 3 := by
  simp only [WideField.length,FieldEntry.zone,codes,data,List.length_append,List.length_reverse,
    List.length_map,List.length_cons,List.length_nil,(bound h).2.2,raw,FrameEntry.bits]
  omega

end ATL.Complexity.WideLayout
