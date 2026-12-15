import ATL.Complexity.FieldReturn

/-! Restore the actual framed tape after the virtual index check.
The output head is one cell before the stop as required by carry. -/
namespace ATL.Complexity.FieldExit
open Encoding Block TickPath TapeView TapeSweep FieldGap FieldPrep FieldEntry FieldReturn

def time (xs : List D) (v b : Word) :=
  1+b.length+1+((zone xs v).length+1)+(xs.length+1)

theorem switch (z : List D) (l r : Strip) (ne : z ≠ []) :
    Path finish (prev 1 ((z.map hide).reverse ++ l) r) 1
      (prev 2 ((z.map hide).reverse ++ l) r) := by
  rw [← List.map_reverse]
  cases e : z.reverse with
  | nil => simp [ne] at e
  | cons x t => rcases five x with rfl | rfl | rfl | rfl | rfl <;> exact stay _ _ rfl rfl

theorem path (u : Word) (xs : List D) (v b r : Word) (h : safe xs)
    (last : ∃ l, (raw 8 u).reverse = .input false :: l) :
    Path finish (view 0 ((raw 8 b).reverse ++ (((zone xs v).map hide).reverse ++ (raw 8 u).reverse))
      (raw 8 r ++ [.blank])) (time xs v b)
      (prev 4 (prior u xs) (tail (v ++ b) r ++ [.blank])) := by
  obtain ⟨l,e⟩ := last
  let t := (b.map seen).map showCell ++ (raw 8 r ++ [Symbol.blank])
  let a := Symbol.input (extra := 8) false :: l
  have x := mark b r (((zone xs v).map hide).reverse ++ a) (by simp [a])
  have y := switch (zone xs v) a t (by simp [zone])
  have z := recover (zone xs v) l t
  have f := cross xs a ((v.map seen).map showCell ++ t) h (by simp [a])
  simp only [zone,List.map_append,List.map_cons,List.append_assoc,List.cons_append] at x y z
  rw [prior,e]
  simpa only [time,zone,tail,List.map_append,List.map_cons,List.append_assoc,List.cons_append,
    t,a] using join (join (join x y) z) f

theorem last (k p q : Positive) :
    ∃ l, (raw 8 (headers k p q)).reverse = .input false :: l := by
  simp [headers,GameHeaders.bits,positive,WidthEntry.header,raw]

theorem prev_eq (l r : Strip) (ne : l ≠ []) :
    prev (4 : Fin 5) l (r ++ [.blank]) =
      ⟨4,(l.length : Int)-1,tape (l.reverse ++ r)⟩ := by
  cases l with
  | nil => contradiction
  | cons x l =>
    simp only [prev,view,List.reverse_cons,List.append_assoc,List.singleton_append,
      List.length_cons,Int.natCast_add,Int.natCast_one,Int.add_sub_cancel]
    rw [← List.cons_append,← List.append_assoc,FieldEntry.pad]

theorem exit (k p q : Positive) (xs : List D) (v b r : Word) (h : safe xs) :
    let a := headers k p q
    let g := gap a (zone xs v)
    DecisionLink.Call finish (g.cut+g.width+b.length)
      (GapTape.expand g (GapIndex.source k p q (b ++ r))) (time xs v b)
      true (pos a xs-1) (initial a xs (v ++ b) r) := by
  let a := headers k p q
  have x := path a xs v b r h (last k p q)
  have ne : prior a xs ≠ [] := by
    obtain ⟨l,e⟩ := last k p q
    simp [prior,a,e]
  rw [prev_eq _ _ ne] at x
  dsimp only [GapIndex.source]
  rw [FieldGap.split,expanded]
  simp only [prior,view,List.reverse_append,List.reverse_reverse,List.length_append,
    List.length_reverse,List.length_map,raw,← List.append_assoc,FieldEntry.pad,
    Int.natCast_add] at x
  rw [Int.add_comm (xs.length : Int),show (b.length : Int)+(zone xs v).length+a.length =
    (a.length : Int)+(zone xs v).length+b.length by omega] at x
  refine ⟨4,?_,rfl⟩
  simpa only [a,gap,initial,pos,raw,List.map_append,List.append_assoc,
    show finish.start = 0 from rfl] using x

end ATL.Complexity.FieldExit
