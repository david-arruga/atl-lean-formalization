import ATL.Complexity.WheelRead

/-! Synchronize the spent prefix with the reply rank. A wrap is
exactly a carry past the last digit, even for a one-entry table. -/
namespace ATL.Complexity.WheelIndex
open Encoding MenuLayout MenuSweep MenuOrdinal WheelControl DecisionLink

variable {k : Nat} (d : Menus k) (f : Nat → Bool) (r : WidthControl.Strip)

def tailBits (i : Nat) :=
  row ((List.range i).map f) ((List.range' i (entries d-i)).map f) r

theorem start : tailBits d f r 0 = TapeView.raw 3 ((List.range (entries d)).map f) ++ .blank :: r := by
  rw [tailBits,Nat.sub_zero,← List.range_eq_range']
  rfl

variable {d} {es : Digits}

theorem cursor (h : Ready d es) :
    let i := value es
    let u := (List.range i).map f
    let v := (List.range' (i+1) (entries d-(i+1))).map f
    tailBits d f r i = row u (f i :: v) r ∧
    WheelRead.after u (f i) v r = tailBits d f r (value (result es)) := by
  dsimp only
  have z := (bound h).2.1
  constructor
  · rw [tailBits,show entries d-value es = entries d-(value es+1)+1 by omega,
      List.range'_succ,List.map_cons]
  · cases e : inc es with
    | none =>
      obtain ⟨len,eq⟩ := MenuStream.last h e
      have g := (reset_spec (fresh d)).2.2.1
      rw [(layout d).1] at g
      rw [eq,g,WheelRead.after,show entries d-(value es+1) = 0 by omega,start,
        show entries d = value es+1 by omega,List.range_succ,List.map_append]
      rfl
    | some ds =>
      have a := MenuOrdinal.advance es
      rw [e] at a
      have same : value ds = value es+1 := a.2
      have l := (bound (MenuStream.more h e).1).2.1
      have ne : ((List.range' (value es+1) (entries d-(value es+1))).map f).isEmpty = false := by
        rw [show entries d-(value es+1) = entries d-(value es+2)+1 by omega,
          List.range'_succ,List.map_cons]
        rfl
      rw [WheelRead.after,ne,result,e]
      change row _ _ _ = tailBits d f r (value ds)
      rw [same,tailBits,List.range_succ,List.map_append]
      rfl

theorem call (l : WidthControl.Strip) (h : Ready d es) :
    Call machine (MenuCall.pos l d) (MenuCall.frame l es (tailBits d f r (value es)))
      (2*value es+6) (f (value es)) (MenuCall.pos l d)
        (MenuCall.frame l es (tailBits d f r (value (result es)))) := by
  obtain ⟨a,b⟩ := cursor f r h
  rw [a,← b]
  simpa only [List.length_map,List.length_range] using WheelRead.call l r h
    ((List.range (value es)).map f) ((List.range' (value es+1) (entries d-(value es+1))).map f)
    (f (value es))

end ATL.Complexity.WheelIndex
