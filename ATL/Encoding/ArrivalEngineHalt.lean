import ATL.Encoding.ArrivalEngineTransfer

/-! Exact first halt with the complete shared word in the input position.
Other tapes may contain counters. No code ever reads them after completion. -/
namespace ATL.Encoding.Listed.Forward.Engine
def time (x : GameInput) := (through x + moves (finalDeck x)) + 1

def target (x : GameInput) := buffer (finalDeck x) .done (Tape.assemble (Slices.view x)).1.1 [] []

theorem execution (x : GameInput) :
    run (time x) (boot (encodeGame x)) = target x ∧
    ∀ n, (run n (boot (encodeGame x))).pc = .done ↔ time x ≤ n := by
  let t := through x + moves (finalDeck x)
  have pre : run t (boot (encodeGame x)) =
      buffer (finalDeck x) .refs (Tape.assemble (Slices.view x)).1.1 [] [] := by
    unfold t
    rw [add,rows,transfer,output]
  have g : run (t+1) (boot (encodeGame x)) = target x := by rw [add t,pre]; rfl
  change _ ∧ ∀ n, _ ↔ t+1 ≤ n
  refine ⟨g,fun n => ⟨?_,?_⟩⟩
  · intro f
    apply Classical.byContradiction
    intro late
    obtain ⟨j,e⟩ := Nat.exists_eq_add_of_le (show n ≤ t by omega)
    rw [e,add,fixed f] at pre
    rw [pre] at f
    contradiction
  · intro le
    obtain ⟨j,e⟩ := Nat.exists_eq_add_of_le le
    rw [e,add,g,fixed (by rfl)]
    rfl

theorem sharp (n : Nat) :
    let x := Diagonal.game n
    (encodeGame x).length^3 ≤ 15^3*time x := by
  intro x
  apply Nat.le_trans (Feed.sharp n)
  apply Nat.mul_le_mul_left
  unfold time through x
  omega

end ATL.Encoding.Listed.Forward.Engine
