import ATL.Complexity.StripCursor

/-! Pair equal-width vectors. Consumed bits of the first vector become
blank. A separate alphabet records the processed prefix of the second. -/
namespace ATL.Complexity.PairSweep
open Encoding RegionTape StackTravel StripCursor TickPath DecisionLink

def tagged (b : Bool) : Cell := if b then .work 4 else .work 3
def raw (w : Word) := TapeView.raw 21 w
def marks (w : Word) := w.map tagged
def carry (b : Bool) : Fin 8 := if b then 2 else 1
def seek (b : Bool) : Fin 8 := if b then 4 else 3

def machine (f : Bool → Bool → Bool) : Machine 8 21 where
  start := 0
  answer p := if p == 7 then some true else none
  transition p x :=
    match p.val with
    | 0 => match x with
      | .input b => ⟨carry b,.blank,.right⟩
      | _ => ⟨6,.blank,.right⟩
    | 1 | 2 => if x = sep then ⟨seek (p == 2),x,.right⟩ else ⟨p,x,.right⟩
    | 3 | 4 => match x with
      | .input b => ⟨5,tagged (f (p == 4) b),.left⟩
      | _ => ⟨p,x,.right⟩
    | 5 => if x = .blank then ⟨0,x,.right⟩ else ⟨5,x,.left⟩
    | _ => if x = sep then ⟨7,x,.right⟩ else ⟨6,.input (x == tagged true),.right⟩

variable (f : Bool → Bool → Bool) (s : Tape 21)

theorem remove (xs : Strip) (base : clear s) (x : Cell) (q : Fin 8)
    (cmd : (machine f).transition 0 x = ⟨q,.blank,.right⟩) :
    Path (machine f) ⟨0,origin (x :: xs),store s (x :: xs)⟩ 1
      ⟨q,origin xs,store s xs⟩ := by
  have a := CellSweep.changeCell (p := 0) rfl (point s [] xs x) cmd
  rw [List.nil_append,erase s xs x base,show origin (x :: xs)+Motion.right.offset =
    origin xs by simp [origin,Motion.offset]; omega] at a
  exact a

theorem across (a d : Word) (xs : Strip) (b : Bool) :
    let w := raw a ++ sep :: (marks d ++ xs)
    Path (machine f) ⟨carry b,origin w,store s w⟩ (a.length+1+d.length)
      ⟨seek b,origin xs,store s w⟩ := by
  have p := forward s [] (raw a) (sep :: (marks d ++ xs)) (M := machine f) (p := carry b)
    (by cases b <;> rfl) (by
      intro c h
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp h
      cases b <;> rfl)
  have z := InputCursor.unchanged (M := machine f) (p := carry b) (q := seek b)
    (m := .right) (by cases b <;> rfl) (point s (raw a) (marks d ++ xs) sep)
    (by cases b <;> rfl)
  rw [show origin (sep :: (marks d ++ xs))+Motion.right.offset =
    origin (marks d ++ xs) by simp [origin,Motion.offset]; omega] at z
  have y := forward s (raw a ++ [sep]) (marks d) xs (M := machine f) (p := seek b)
    (by cases b <;> rfl) (by
      intro c h
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp h
      cases b <;> cases u <;> rfl)
  simp only [List.append_assoc,List.singleton_append,marks,List.length_map] at y
  simp only [List.nil_append,raw,TapeView.raw,List.length_map] at p
  exact join (join p z) y

end ATL.Complexity.PairSweep
