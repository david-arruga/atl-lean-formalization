import ATL.Complexity.TagExit
import ATL.Complexity.StackDriver

/-! A complete first-state sample from a real instruction. Only for a
singleton game is the resulting vector already the full report. -/
namespace ATL.Complexity.FirstAtom
open Encoding Instructions RegionPass AtomSite RegionTape DecisionLink DecisionSeq
  RowLookup FencedPrefix LabelAddress

def toZero : Machine 4 21 where
  start := 0
  answer p := if p == 3 then some true else none
  transition p x := ⟨if p == 0 then 1 else if p == 1 then 2 else 3,x,.right⟩

theorem cross (s : Tape 21) : Call toZero (-3) s 3 true 0 s := by
  have move (i : Int) (p q : Fin 4) (live : toZero.answer p = none)
      (cmd : ∀ x, toZero.transition p x = ⟨q,x,.right⟩) :
      TickPath.Path toZero ⟨p,i,s⟩ 1 ⟨q,i+1,s⟩ :=
    InputCursor.unchanged live rfl (cmd _)
  have g := TickPath.join (TickPath.join (move (-3) 0 1 rfl (fun _ => rfl))
    (move (-3+1) 1 2 rfl (fun _ => rfl))) (move (-3+1+1) 2 3 rfl (fun _ => rfl))
  rw [show (-3 : Int)+1+1+1 = 0 by decide] at g
  exact ⟨3,g,rfl⟩

abbrev beginRow := follow TagEntry.machine (follow (StackPush.machine sep)
  (follow toZero PrefixCursor.machine))
abbrev machine := follow beginRow (follow RowSample.machine TagExit.machine)

variable (x : GameInput) (j : Nat) (a : Fin x.atoms.val) (st : List (Report x.states.val))

def pushed := Symbol.input (x.rows (zero x)).labels[a.val] :: sep :: cells st

theorem start (h : Here x j a) :
    let n := (encodeGame x).length
    ∃ t ≤ j+14+2*(cells st).length+8*(n+2)^2,
      Call beginRow j (layout x st) t true (RowLookup.first x (zero x))
        (store (fixed x j) (sep :: cells st)) := by
  have good : ∀ y ∈ sep :: cells st, Good y := by
    intro y m
    rcases List.mem_cons.mp m with rfl | m
    · rfl
    · exact stored st _ m
  obtain ⟨t,l,p⟩ := enter x j a _ h good
  have z := pass (TagEntry.rewind x j a _ h)
    (pass (StackPush.call _ _ sep (TagEntry.clear x j) (CellSweep.dense st)) (pass (cross _) p))
  have cap := WidthCheck.quadratic (encodeGame x).length
  exact ⟨_,by omega,z⟩

def budget (n s : Nat) := 8*(n+2)^2+(n+1)*(4*n+7)+6*n+4*s+35

theorem sample (h : Here x j a) :
    ∃ t ≤ budget (encodeGame x).length (cells st).length,
      Call machine j (layout x st) t true j (store (ProgramIndex.result x) (pushed x a st)) := by
  obtain ⟨t,l,p⟩ := start x j a st h
  have c := RowSample.call x j a (zero x) h (sep :: cells st)
    (by simp [sep,CellSweep.dense])
  have lt := before x j a (zero x) h
  have g := pass p (pass c (TagExit.resume x j a _ h _ (Nat.le_of_lt lt)))
  have cap := RowSample.bound x j a (zero x) h (sep :: cells st).length
  have upper := (span x j a h).1
  rw [List.length_cons] at cap g
  exact ⟨_,by unfold budget; omega,g⟩

theorem singleton (q : x.states.val = 1) :
    StackDriver.Handles machine x (.atom a)
      (budget (encodeGame x).length ((encodeGame x).length*((encodeGame x).length+1))) := by
  intro i m r e s out room step
  cases step
  obtain ⟨t,le,g⟩ := sample x i a s ⟨m,r,e⟩
  have f := footprint x s (Nat.le_of_lt room)
  have z : (RegionEval.atom x a).bits.toList = [(x.rows (zero x)).labels[a.val]] := by
    apply List.ext_getElem
    · simp [q]
    · intro k l u
      rw [List.length_singleton] at u
      obtain rfl : k = 0 := by omega
      simp [RegionEval.atom,zero]
  refine ⟨t,by unfold budget at *; omega,?_⟩
  unfold layout; rw [cells,z]
  exact g

end ATL.Complexity.FirstAtom
