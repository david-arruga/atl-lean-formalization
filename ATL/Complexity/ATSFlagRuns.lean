import ATL.Complexity.ATSFlagPieces
import ATL.Complexity.ATSPrintVisitPath

/-! Quadratic path for the full table, including empty tables,
empty rows, empty menus, and true and false candidate flags. The
output is in reverse streaming order on the output stack. -/
namespace ATL.Complexity.ATSFlagScan
open Encoding ATSStack ATSPrintIndex
open ATSPrintVisit (Track stacks)

theorem writeAction (w : Word) :
    Writes (.visit ATSPrintVisit.program.start) .actions (flags w) (showAction w)
      (100*(flags w).length^2) := by
  intro s r
  have h := liftPath (ATSPrintVisit.path w s r)
  have e : program.Path (liftVisit ⟨.done,stacks s ((ATSPrintVisit.output w).reverse ++ r)⟩) 1
      ⟨.actions,stacks s ((showAction w).reverse ++ r)⟩ := by
    apply Program.Path.step
    apply congrArg (State.mk Control.actions)
    funext k
    cases k <;> rfl
  rw [flags_input_length,flags_input]
  apply (h.trans e).mono
  have g : (w.length+1)^2 ≤ (2*w.length+1)^2 :=
    Nat.pow_le_pow_left (by omega) _
  have p : 0 < (w.length+1)^2 := Nat.pow_pos (by omega)
  omega

theorem writeMenu (m : List Word) :
    Writes .actions .menus (menu m) (showMenu m) (100*(menu m).length^2) :=
  traverse flags showAction m actionMore writeAction actionStop (by decide)

theorem writeRow (x : Row) :
    Writes .labels .rows (row x) (showRow x) (100*(row x).length^2) := by
  have h := traverse menu showMenu x.menus menuMore writeMenu menuStop (by decide)
  have g := join_bound (writeLabels x.labels) h
  rw [List.append_assoc] at g
  exact g

theorem writeRows (xs : List Row) :
    Writes .rows .done (bits xs) (xs.flatMap showRow) (100*(bits xs).length^2) := by
  have h := traverse row showRow xs rowMore writeRow rowStop (by decide)
  rw [List.append_nil] at h
  exact h

theorem writeTable (xs : List Row) :
    Writes .init .done (bits xs) (render xs) (1+100*(bits xs).length^2) :=
  first.seq (writeRows xs)

theorem runs (rows : List Row) :
    program.Path (entry rows) (1000*((bits rows).length+1)^2) (finish rows) := by
  have h := writeTable rows [] []
  simp only [List.append_nil] at h
  apply h.mono
  have h₁ : (bits rows).length^2 ≤ ((bits rows).length+1)^2 :=
    Nat.pow_le_pow_left (by omega) _
  have h₂ : 0 < ((bits rows).length+1)^2 := Nat.pow_pos (by omega)
  omega

theorem installed (rows : List Row) :
    program.Path (program.initial (bits rows)) (1000*((bits rows).length+1)^2)
      ⟨.done,stacks [] (render rows).reverse⟩ := by
  rw [initial]
  exact runs rows

end ATL.Complexity.ATSFlagScan
