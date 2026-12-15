import ATL.Complexity.TableCycle

/-! A concrete field control for the two smallest state counts.
Visited bits remain recoverable to the right of the stop. -/
namespace ATL.Complexity.BitSlot
open Encoding TickPath TapeView TapeSweep WidthControl WidthReturn MenuCarry MenuSweep MenuCall
open MenuLayout

abbrev P := Fin 5
def seen (b : Bool) : Cell3 := if b then .work 1 else .work 0

def reader (two : Bool) : Machine 5 3 where
  start := 0
  answer p := if p.val < 3 then none else some (p == 3)
  transition p x :=
    match p.val with
    | 0 => ⟨1,x,.right⟩
    | 1 =>
      match x with
      | .input b => if two || !b then ⟨2,seen b,.left⟩ else ⟨4,x,.stay⟩
      | .work _ => ⟨1,x,.right⟩
      | .blank => ⟨4,x,.stay⟩
    | _ => ⟨if x == stopCell then 3 else 2,x,.left⟩

def window (w r : Word) : Strip := (w.take (w.length-r.length)).map seen ++ suffixCells r

theorem split_window (u r : Word) : window (u ++ r) r = u.map seen ++ suffixCells r := by
  simp [window]

def atBit (l : Strip) (u w : Word) :=
  view (1 : P) (u.reverse.map seen ++ stopCell :: l) (suffixCells w)

theorem seek (two : Bool) (l : Strip) (u w : Word) :
    Path (reader two) (view 0 l (stopCell :: (u.map seen ++ suffixCells w))) (1+u.length)
      (atBit l u w) := by
  have a := forward u seen seen (stopCell :: l) (suffixCells w) (M := reader two)
    (p := 1) rfl (by intro b; cases b <;> rfl)
  exact join (right _ _ rfl rfl) a

theorem accept (two b : Bool) (l : Strip) (u w : Word) (ne : l ≠ []) (ok : two || !b) :
    Path (reader two) (atBit l u (b :: w)) (1+u.length+1)
      (prev 3 l (stopCell :: ((u ++ [b]).map seen ++ suffixCells w))) := by
  have a := back (l := u.reverse.map seen ++ stopCell :: l) (suffixCells w)
    (by simp) (M := reader two) (p := 1) (q := 2) (x := .input b) (y := seen b)
    rfl (by cases b <;> cases two <;> first | rfl | contradiction)
  have c := TapeSweep.reverse u.reverse seen seen (l := stopCell :: l) (seen b :: suffixCells w)
    (by simp) (M := reader two) (p := 2) rfl (by intro x; cases x <;> rfl)
  rw [List.reverse_reverse,List.length_reverse] at c
  rw [List.map_append,List.append_assoc,List.map_singleton,List.singleton_append]
  exact join (join a c) (back _ ne rfl rfl)

theorem reject (two : Bool) (l : Strip) (u w : Word)
    (bad : w = [] ∨ (two = false ∧ ∃ t, w = true :: t)) :
    ∃ j v, Path (reader two) (atBit l u w) 1 ⟨4,j,v⟩ := by
  rcases bad with rfl | ⟨rfl,t,rfl⟩
  · exact ⟨_,_,stay _ _ rfl rfl⟩
  · exact ⟨_,_,stay _ _ rfl rfl⟩

end ATL.Complexity.BitSlot
