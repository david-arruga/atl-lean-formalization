import ATL.Encoding.ArrivalEngineSetup

/-! A nonempty reference accumulator lets the directory append the
hit references directly after the original identities. -/
namespace ATL.Encoding.Listed.Forward.Engine
open Slices MenuControl

theorem framed (x : GameInput) :
    let a := enter x (Feed.start x)
    Feed.run (Feed.time x) a = enter x (Feed.target x) ∧
    ∀ n, (Feed.run n a).pc = .done ↔ Feed.time x ≤ n := by
  have g := Feed.first _ _ _ _ (putTree x.formula []) (push (Preamble.output x) []) _ []
    (Feed.fits x) (Nat.le_refl _) (Ticket.initial (Ticket.start x))
  rw [show (parts x).length = x.states.val by simp [parts]] at g
  rw [Feed.start,Feed.suffix]
  simp only [enter,Feed.target,Feed.finalState,Feed.st,Feed.aux,push,List.append_nil] at g ⊢
  exact g

theorem appended (x : GameInput) :
    run (Feed.time x) (directory (enter x (Feed.start x))) =
      directory (enter x (Feed.target x)) := by
  rw [← (framed x).1]
  apply trace directory (fun i => Feed.run i (enter x (Feed.start x)))
  intro i lt
  have h : (Feed.run i (enter x (Feed.start x))).pc ≠ .done :=
    fun e => Nat.not_le_of_lt lt (((framed x).2 i).mp e)
  rw [directory_step _ h,Feed.add i]
  rfl

def finalDeck (x : GameInput) := (directory (enter x (Feed.target x))).store

def through (x : GameInput) := setup x + (Feed.time x+1)

theorem rows (x : GameInput) :
    run (through x) (boot (encodeGame x)) = ⟨.rows,finalDeck x⟩ := by
  rw [through,add,start,add,appended]
  rfl

end ATL.Encoding.Listed.Forward.Engine
