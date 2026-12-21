import ATL.Encoding.ArrivalFeedDirectory

/-! Only the zero-row test can signal completion. The final state
retains both outputs, the input suffix and the number of issued identifiers. -/
namespace ATL.Encoding.Listed.Forward.Feed
open Slices Tags MenuControl Wire.Pull.Header
variable {k p : Nat}

theorem fixed {x : State} (h : x.pc = .done) (n : Nat) : run n x = x := by
  obtain ⟨q,a,d⟩ := x
  change q = .done at h
  subst q
  induction n with
  | zero => rfl
  | succ n ih => exact ih

def finalState (u : Nat) (i f c o : Word) (p k d : Nat) :=
  st .done i f [] c (Stack.unary (indexWidth u)) o 0 p k d 0 0 0 0

theorem first (d u b : Nat) (rs : List (Part k p)) (i f c o : Word)
    (len : Fits d rs) (h : b+volume rs ≤ u) (rep : Ticket.Represents u b c) :
    let x := boundary u (rs.flatMap raw ++ i) f c o rs.length p k d
    let y := finalState u i (push (rs.flatMap Part.dest) f) (RowMachine.register c rs)
      (push (Tape.directory u (build b) rs).block.out.bits o) p k d
    let t := elapsed d u b rs + 1
    run t x = y ∧ ∀ n, (run n x).pc = .done ↔ t ≤ n := by
  intro x y t
  have pre := batch d u b rs i f c o len h rep
  have g : run t x = y := by unfold t x; rw [add,pre]; rfl
  refine ⟨g,fun n => ⟨?_,?_⟩⟩
  · intro stop
    apply Classical.byContradiction
    intro late
    unfold t at late
    obtain ⟨j,e⟩ := Nat.exists_eq_add_of_le (show n ≤ elapsed d u b rs by omega)
    rw [e,add,fixed stop] at pre
    unfold x at stop
    rw [pre] at stop
    contradiction
  · intro le
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le le
    rw [add,g,fixed (by rfl)]
    rfl

end ATL.Encoding.Listed.Forward.Feed
