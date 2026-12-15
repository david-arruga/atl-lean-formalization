import ATL.Complexity.WideField

/-! The last zero of tag 000 can serve as the temporary stop.
The previous cell exists since the signature precedes every token. -/
namespace ATL.Complexity.AtomMark
open Encoding TickPath TapeView TapeSweep FieldGap FieldEntry

def mark : Machine 3 8 where
  start := 0
  answer p := if p == 2 then some true else none
  transition p x := if p == 0 then ⟨1,x,.left⟩ else ⟨2,showCell stop,.stay⟩

def clean : Machine 4 8 where
  start := 0
  answer p := if p == 3 then some true else none
  transition p x :=
    match p.val with
    | 0 => ⟨1,x,.right⟩
    | 1 => ⟨2,.input false,.right⟩
    | _ =>
      match x with
      | .work a => ⟨2,.input (a == 1),.right⟩
      | _ => ⟨3,x,.stay⟩

def codes (g : Word) : List D := g.map (fun b => if b then 1 else 0)

theorem safe (g : Word) : FieldPrep.safe (codes g) := by
  intro x h
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp h
  cases b <;> decide

theorem raw_eq (g : Word) : (codes g).map showCell = raw 8 g := by
  induction g with
  | nil => rfl
  | cons b g ih =>
    cases b <;> simp only [codes,List.map_cons,raw] at ih ⊢ <;> rw [ih] <;> rfl

theorem layout (a g b r : Word) :
    initial a (codes g) b r =
      tape (raw 8 (a ++ g) ++ showCell stop :: ((b.map seen).map showCell ++ raw 8 r)) := by
  rw [initial,raw_eq,FieldPrep.tail]
  simp [raw]

theorem pos_eq (a g : Word) : pos a (codes g) = ((a ++ g).length : Int) := by
  simp [pos,codes]

theorem enter (a g w : Word) :
    DecisionLink.Call mark ((a ++ g).length+1 : Nat)
      (Machine.initialTape ((a ++ g) ++ false :: w)) 2 true (pos a (codes g))
      (initial a (codes g) [] w) := by
  let l := (raw 8 (a ++ g)).reverse
  have x : Path mark (view 0 (.input false :: l) (raw 8 w ++ [.blank])) 1
      (view 1 l (.input false :: (raw 8 w ++ [.blank]))) := by
    cases w <;> exact left _ _ rfl rfl
  have y := join x (stay l (raw 8 w ++ [Symbol.blank]) (M := mark)
    (p := 1) (q := 2) (x := .input false) (y := showCell stop) rfl rfl)
  simp only [view,l,List.reverse_cons,List.reverse_reverse,List.append_assoc,List.singleton_append,
    List.length_cons,List.length_reverse,show (raw 8 (a ++ g)).length = (a ++ g).length by simp [raw]]
    at y
  rw [pos_eq,layout,← input]
  simp only [← List.cons_append,← List.append_assoc,FieldEntry.pad] at y
  refine ⟨2,?_,rfl⟩
  simpa only [raw,List.map_append,List.map_cons,List.map_nil,List.nil_append,List.append_assoc,
    List.cons_append,show mark.start = 0 from rfl] using y

theorem start (l r : Strip) (ne : l ≠ []) :
    Path clean (prev 0 l (showCell stop :: r)) 2
      (view 2 (.input false :: l) r) := by
  cases l with
  | nil => contradiction
  | cons x l =>
    have p : Path clean (view 0 l (x :: showCell stop :: r)) 1
        (view 1 (x :: l) (showCell stop :: r)) := right _ _ rfl rfl
    exact join (u := 1) p (right _ _ rfl rfl)

theorem restore (a g b r : Word) (ne : a ≠ []) :
    DecisionLink.Call clean (pos a (codes g)-1) (initial a (codes g) b r)
      (2+b.length+1) true ((a ++ g).length+1+b.length : Nat)
      (Machine.initialTape ((a ++ g) ++ false :: (b ++ r))) := by
  let l := (raw 8 (a ++ g)).reverse
  let z := raw 8 r ++ [Symbol.blank]
  have h : l ≠ [] := by simp [l,raw,ne]
  have x := start l ((b.map seen).map showCell ++ z) h
  have y := forward b (showCell ∘ seen) Symbol.input (.input false :: l)
    z (M := clean) (p := 2) rfl (by intro c; cases c <;> rfl)
  rw [← List.map_map,List.map_reverse] at y
  have endStep : Path clean (view 2 (b.reverse.map Symbol.input ++ .input false :: l) z) 1
      (view 3 (b.reverse.map Symbol.input ++ .input false :: l) z) := by
    cases r <;> exact stay _ _ rfl rfl
  rw [List.map_reverse] at endStep
  have p := join (join x y) endStep
  have e : prev (0 : Fin 4) l (showCell stop :: ((b.map seen).map showCell ++ z)) =
      ⟨0,(l.length : Int)-1,tape (l.reverse ++ showCell stop :: ((b.map seen).map showCell ++ z))⟩ := by
    generalize l = u at *
    cases u with
    | nil => contradiction
    | cons => simp [prev,view]
  rw [e] at p
  simp only [view,l,z,List.reverse_reverse,List.reverse_append,List.reverse_cons,
    List.length_reverse,List.length_append,List.length_cons,← List.cons_append,
    ← List.append_assoc,FieldEntry.pad,List.length_map,raw] at p
  rw [pos_eq,layout,← input]
  refine ⟨3,?_,rfl⟩
  simpa only [raw,List.map_append,List.map_cons,List.nil_append,List.append_assoc,List.cons_append,
    List.length_map,List.length_append,show clean.start = 0 from rfl,Nat.add_comm b.length]
    using p

end ATL.Complexity.AtomMark
