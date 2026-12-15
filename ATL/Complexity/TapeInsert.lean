import ATL.Complexity.MenuCarry

/-! Insert a work cell at the current cursor. Carry the displaced bit
in finite control until the right blank, then return to the new cell. -/
namespace ATL.Complexity.TapeInsert
open Encoding TickPath TapeView TapeSweep WidthControl WidthReturn

abbrev P := Fin 5
def hold (b : Bool) : P := if b then 2 else 1

def insertTM (m : Fin 3) : Machine 5 3 where
  start := 0
  answer p := if p == 4 then some true else none
  transition p x :=
    let y := if p == 0 then Symbol.work m else Symbol.input (p == 2)
    if p == 3 then
      if x == .work m then ⟨4,x,.stay⟩ else ⟨3,x,.left⟩
    else match x with
    | .input b => ⟨hold b,y,.right⟩
    | _ => ⟨3,y,.stay⟩

def push (m : Fin 3) (z : Option Bool) : Cell3 :=
  match z with
  | none => .work m
  | some b => .input b

def state (z : Option Bool) : P := z.elim 0 hold

theorem shift (m : Fin 3) (w : Word) (l : Strip) (z : Option Bool) :
    Path (insertTM m) (view (state z) l (suffixCells w)) (w.length+1)
      (prev 3 (w.reverse.map Symbol.input ++ push m z :: l) []) := by
  induction w generalizing l z with
  | nil =>
    apply stay
    · cases z with
      | none => rfl
      | some b => cases b <;> rfl
    · cases z with
      | none => rfl
      | some b => cases b <;> rfl
  | cons b w ih =>
    have h : Path (insertTM m) (view (state z) l (suffixCells (b :: w))) 1
        (view (state (some b)) (push m z :: l) (suffixCells w)) := by
      cases z with
      | none => exact right _ _ rfl rfl
      | some a => cases a <;> exact right _ _ rfl rfl
    rw [List.reverse_cons,List.map_append,List.append_assoc,List.map_singleton,
      List.singleton_append,List.length_cons,show w.length+1+1 = 1+(w.length+1) by omega]
    exact join h (ih _ (some b))

theorem path (m : Fin 3) (l : Strip) (w : Word) :
    Path (insertTM m) (view 0 l (suffixCells w)) (2*w.length+2)
      (view 4 l (.work m :: raw 3 w)) := by
  have r := TapeSweep.reverse w.reverse Symbol.input Symbol.input (l := .work m :: l)
    [] (by simp) (M := insertTM m) (p := 3) rfl (by intro; rfl)
  rw [List.reverse_reverse,List.length_reverse,List.append_nil] at r
  rw [show 2*w.length+2 = w.length+1+w.length+1 by omega]
  exact join (join (shift m w l none) r) (stay _ _ rfl (by simp [insertTM]))

end ATL.Complexity.TapeInsert
