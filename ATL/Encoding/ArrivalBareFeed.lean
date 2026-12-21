import ATL.Encoding.ArrivalBarePilot

/-! Stop the directory at the exact boundary, regardless of the following
bits. Only the untouched input stack differs from the original endpoint. -/
namespace ATL.Encoding.Listed.Forward.Bare
open Engine Slices

def endRows (x : GameInput) (v : Word) : Feed.State :=
  { enter x (Feed.target x) with
    aux := { (enter x (Feed.target x)).aux with input := v } }

theorem directoryRun (x : GameInput) (v : Word) :
    Feed.run (Feed.time x) (beginRows x v) = endRows x v ∧
    ∀ n, (Feed.run n (beginRows x v)).pc = .done ↔ Feed.time x ≤ n := by
  have g := Feed.first _ _ _ _ v (MenuControl.push (Preamble.output x) []) _ []
    (Feed.fits x) (Nat.le_refl _) (Ticket.initial (Ticket.start x))
  rw [show (parts x).length = x.states.val by simp [parts]] at g
  simp only [beginRows,endRows,enter,Feed.target,Feed.finalState,Feed.st,Feed.aux,MenuControl.push,List.append_nil] at g ⊢
  exact g

theorem appendRows (x : GameInput) (v : Word) :
    run (Feed.time x) (directory (beginRows x v)) = directory (endRows x v) := by
  rw [← (directoryRun x v).1]
  apply trace directory (fun i => Feed.run i (beginRows x v))
  intro i lt
  have h : (Feed.run i (beginRows x v)).pc ≠ .done :=
    fun e => Nat.not_le_of_lt lt (((directoryRun x v).2 i).mp e)
  rw [directory_step _ h,Feed.add i]
  rfl

end ATL.Encoding.Listed.Forward.Bare
