import ATL.Complexity.TapeInsert

/-! Remove the work cell by pulling the final blank left through
the suffix. The first displaced bit ends up in the marker position. -/
namespace ATL.Complexity.TapeDelete
open Encoding TickPath TapeView TapeSweep WidthControl WidthReturn

abbrev P := Fin 6
def state (z : Option Bool) : P :=
  match z with
  | none => 2
  | some b => if b then 4 else 3

def cell (z : Option Bool) : Cell3 := z.elim .blank Symbol.input

def deleteTM : Machine 6 3 where
  start := 0
  answer p := if p == 5 then some true else none
  transition p x :=
    let y := if p == 2 then Symbol.blank else Symbol.input (p == 4)
    if p == 0 then ⟨1,x,.right⟩
    else if p == 1 then
      if x == .blank then ⟨2,x,.left⟩ else ⟨1,x,.right⟩
    else match x with
    | .input b => ⟨state (some b),y,.left⟩
    | _ => ⟨5,y,.stay⟩

theorem pull (m : Fin 3) (l : Strip) (w : Word) (z : Option Bool) (r : Strip) :
    Path deleteTM (prev (state z) (raw 3 w ++ .work m :: l) r) (w.length+1)
      (view 5 l (raw 3 w.reverse ++ cell z :: r)) := by
  induction w generalizing z r with
  | nil =>
    cases z with
    | none => exact stay _ _ rfl rfl
    | some b => cases b <;> exact stay _ _ rfl rfl
  | cons b w ih =>
    have a := back (l := raw 3 w ++ .work m :: l) r (by simp) (M := deleteTM)
      (p := state z) (q := state (some b)) (x := .input b) (y := cell z)
      (by cases z with
          | none => rfl
          | some c => cases c <;> rfl)
      (by cases z with
          | none => rfl
          | some c => cases c <;> rfl)
    rw [List.reverse_cons,List.length_cons,show w.length+1+1 = 1+(w.length+1) by omega]
    simp only [raw,List.map_append,List.map_singleton,List.append_assoc,List.singleton_append]
    exact join a (ih (some b) (cell z :: r))

theorem path (m : Fin 3) (l : Strip) (w : Word) :
    Path deleteTM (view 0 l (.work m :: suffixCells w)) (2*w.length+3)
      (view 5 l (suffixCells w ++ [.blank])) := by
  have a := forward w Symbol.input Symbol.input (.work m :: l) [.blank]
    (M := deleteTM) (p := 1) rfl (by intro; rfl)
  have b := back (l := raw 3 w.reverse ++ .work m :: l) [] (by simp)
    (M := deleteTM) (p := 1) (q := 2) (x := .blank) (y := .blank) rfl rfl
  have c := pull m l w.reverse none [.blank]
  rw [List.reverse_reverse,List.length_reverse] at c
  rw [show 2*w.length+3 = 1+w.length+1+(w.length+1) by omega,suffixCells,
    List.append_assoc]
  exact join (join (join (right _ _ rfl rfl) a) b) c

end ATL.Complexity.TapeDelete
