import ATL.Complexity.ATSFlagWrites

/-! Exact transitions for packed labels and all list boundaries.
There are different final emissions at the row, player and action
levels, including for empty lists. -/
namespace ATL.Complexity.ATSFlagScan
open Encoding ATSStack ATSPrintIndex
open ATSPrintVisit (Track stacks)

theorem flags_input (w : Word) : flags w = ATSPrintVisit.input w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    change flags (b :: w) = true :: b :: ATSPrintVisit.input w
    rw [← ih,flags,flags,pack_cons]
    rfl

theorem flags_input_length (w : Word) : (flags w).length = 2*w.length+1 := by
  rw [flags_input,ATSPrintVisit.input,Prefix.input_length]
  rfl

theorem first : Writes .init .rows [] [false] 1 := by
  intro s r
  apply Program.Path.step
  apply congrArg (State.mk Control.rows)
  funext k
  cases k <;> rfl

theorem rowMore : Writes .rows .labels [true] [] 1 := by
  intro s r
  apply Program.Path.step
  apply congrArg (State.mk Control.labels)
  funext k
  cases k <;> rfl

theorem rowStop : Writes .rows .done [false] [] 1 := by
  intro s r
  apply Program.Path.step
  apply congrArg (State.mk Control.done)
  funext k
  cases k <;> rfl

theorem labelMore (b : Bool) : Writes .labels .labels [true,b] (Flat.label b) 4 := by
  intro s r
  refine ⟨4,Nat.le_refl _,?_⟩
  apply congrArg (State.mk Control.labels)
  funext k
  cases k <;> rfl

theorem labelStop : Writes .labels .menus [false] Flat.sep 2 := by
  intro s r
  refine ⟨2,Nat.le_refl _,?_⟩
  apply congrArg (State.mk Control.menus)
  funext k
  cases k <;> rfl

theorem menuMore : Writes .menus .actions [true] [] 1 := by
  intro s r
  apply Program.Path.step
  apply congrArg (State.mk Control.actions)
  funext k
  cases k <;> rfl

theorem menuStop : Writes .menus .rows [false] [false] 1 := by
  intro s r
  apply Program.Path.step
  apply congrArg (State.mk Control.rows)
  funext k
  cases k <;> rfl

theorem actionMore :
    Writes .actions (.visit ATSPrintVisit.program.start) [true] [] 1 := by
  intro s r
  apply Program.Path.step
  apply congrArg (State.mk (Control.visit ATSPrintVisit.program.start))
  funext k
  cases k <;> rfl

theorem actionStop : Writes .actions .menus [false] Flat.sep 2 := by
  intro s r
  refine ⟨2,Nat.le_refl _,?_⟩
  apply congrArg (State.mk Control.menus)
  funext k
  cases k <;> rfl

theorem writeLabels (w : Word) :
    Writes .labels .menus (flags w) (w.flatMap Flat.label ++ Flat.sep)
      (100*(flags w).length^2) := by
  induction w with
  | nil => exact labelStop.mono (by decide)
  | cons b w ih =>
    have h := join_bound ((labelMore b).mono
      (show 4 ≤ 100*[true,b].length^2 by simp)) ih
    rw [List.flatMap_cons,List.append_assoc]
    have e : flags (b :: w) = [true,b] ++ flags w := by
      rw [flags,flags,pack_cons]
      rfl
    rw [e]
    exact h

end ATL.Complexity.ATSFlagScan
