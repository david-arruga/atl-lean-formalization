import ATL.Encoding.ArrivalBareFeed

/-! Changing the suffix changes neither the number of transfers nor the
first halt. It can even be empty, in which case the bottom is blank. -/
namespace ATL.Encoding.Listed.Forward.Bare
open Engine

def deck (x : GameInput) (v : Word) := (directory (endRows x v)).store

theorem word (x : GameInput) (v : Word) :
    Engine.word (deck x v) = result x ++ v := by
  simp only [Engine.word,deck,directory,endRows,enter,List.reverse_append,MenuControl.push,
    List.append_nil,List.reverse_reverse,result,List.append_assoc]

def target (x : GameInput) (v : Word) := buffer (deck x v) .done (result x ++ v) [] []

theorem execution (x : GameInput) (v : Word) :
    run (time x) (boot (source x ++ v)) = target x v ∧
    ∀ n, (run n (boot (source x ++ v))).pc = .done ↔ time x ≤ n := by
  let t := through x + moves (deck x v)
  have pre : run t (boot (source x ++ v)) = buffer (deck x v) .refs (result x ++ v) [] [] := by
    unfold t through
    rw [add,add (Engine.setup x),setup,add (Feed.time x),appendRows]
    change run (moves (deck x v)) ⟨.rows,deck x v⟩ = _
    rw [transfer,word]
  have g : run (t+1) (boot (source x ++ v)) = target x v := by rw [add t,pre]; rfl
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

end ATL.Encoding.Listed.Forward.Bare
