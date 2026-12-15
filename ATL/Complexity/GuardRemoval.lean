import ATL.Complexity.VisitErase

/-! After removing the stop, the first non-input cell to the left
is the guard. Reuse the same eraser for it and the preceding zero. -/
namespace ATL.Complexity.GuardRemoval
open Encoding TickPath TapeView TapeSweep WidthControl WidthPass MenuCarry VisitErase DecisionSeq

def locate (scan : Bool) : Machine 3 3 where
  start := 0
  answer p := if p == 2 then some true else none
  transition p x :=
    if p == 0 then ⟨1,x,.left⟩
    else if scan && x != guardCell then ⟨1,x,.left⟩ else ⟨2,stopCell,.stay⟩

theorem backOne (scan : Bool) (l r : Strip) (ne : l ≠ []) :
    Path (locate scan) (view 0 l (r ++ [Symbol.blank])) 1 (prev 1 l (r ++ [Symbol.blank])) := by
  cases r with
  | nil => exact back _ ne rfl rfl
  | cons => exact back _ ne rfl rfl

theorem guard (l : Strip) (d : Word) (s : Strip) :
    DecisionLink.Call (locate true) ((raw 3 d).reverse ++ guardCell :: l).length
      (tape (((raw 3 d).reverse ++ guardCell :: l).reverse ++ s))
      (1+d.length+1) true l.length (tape (l.reverse ++ stopCell :: (raw 3 d ++ s))) := by
  have a := backOne true ((raw 3 d).reverse ++ guardCell :: l) s (by simp)
  have b := TapeSweep.reverse d.reverse Symbol.input Symbol.input (l := guardCell :: l)
    (s ++ [Symbol.blank]) (by simp) (M := locate true) (p := 1) rfl (by intro x; cases x <;> rfl)
  rw [List.reverse_reverse,List.length_reverse,List.map_reverse] at b
  have p := join (join a b) (stay l (raw 3 d ++ (s ++ [Symbol.blank])) (M := locate true)
    (p := 1) (q := 2) (x := guardCell) (y := stopCell) rfl rfl)
  simp only [view,← List.cons_append,← List.append_assoc,TapeSplice.pad] at p
  rw [← List.cons_append,← List.append_assoc]
  exact ⟨2,p,rfl⟩

theorem spare (l s : Strip) :
    DecisionLink.Call (locate false) (zero :: l).length (tape ((zero :: l).reverse ++ s))
      2 true l.length (tape (l.reverse ++ stopCell :: s)) := by
  have a := backOne false (zero :: l) s (by simp)
  have p := join a (stay l (s ++ [Symbol.blank]) (M := locate false)
    (p := 1) (q := 2) (x := zero) (y := stopCell) rfl rfl)
  simp only [view,← List.cons_append,← List.append_assoc,TapeSplice.pad] at p
  exact ⟨2,p,rfl⟩

abbrev remove := follow (follow (follow (follow eraseTM (locate true)) eraseTM)
  (locate false)) eraseTM

def cost (d n : Nat) := (2*n+3)+(1+d+1)+(2*(d+n)+3)+2+(2*(d+n)+3)

theorem triple (l : Strip) (d : Word) (s : Strip) (h : Safe s) (g : Safe (raw 3 d ++ s)) :
    let a := (raw 3 d).reverse ++ guardCell :: zero :: l
    DecisionLink.Call remove a.length (tape (a.reverse ++ stopCell :: s))
      (cost d.length s.length) true l.length (tape (l.reverse ++ (raw 3 d ++ s))) := by
  have p := pass (pass (pass (pass (VisitErase.call _ s h) (guard (zero :: l) d s))
    (VisitErase.call _ _ g)) (spare l _)) (VisitErase.call _ _ g)
  simp only [List.length_append,show (raw 3 d).length = d.length by simp [raw]] at p
  simpa only [List.length_append,cost] using p

end ATL.Complexity.GuardRemoval
