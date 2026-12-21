import ATL.Encoding.ListedProjectExpandTable

namespace ATL.Encoding.Listed.Wire.Pull.Project.Expand
open Forward Stack
variable {k p q : Nat}
open Engine (Deck waitOp)
open Feed (idleAux)

def time (d : Bare.Table) := setupTime d + fees d.dict (keysOf d) + 1

def final (d : Bare.Table) (m : Mode) : State :=
  (m,reader d.dict [] (push (result d) []))

theorem before (d : Bare.Table) :
    run (setupTime d + fees d.dict (keysOf d)) (boot (Bare.encode d)) = final d .next := by
  rw [final,result_eq,push_append]
  exact join (setup d) (rows d.dict _ _)

theorem stable (s : State) (h : s.1 = .done) (n : Nat) : run n s = s := by
  rcases s with ⟨p,d⟩
  change p = .done at h
  subst p
  induction n with
  | zero => rfl
  | succ n ih => exact ih

theorem first (d : Bare.Table) :
    run (time d) (boot (Bare.encode d)) = final d .done ∧
    ∀ n, (run n (boot (Bare.encode d))).1 = .done ↔ time d ≤ n := by
  have h := before d
  have e : run (time d) (boot (Bare.encode d)) = final d .done := join h (t := 1) rfl
  refine ⟨e,fun n => ⟨?_,?_⟩⟩
  · intro hn
    apply Classical.byContradiction
    intro g
    unfold time at g
    obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt_succ (Nat.lt_of_not_ge g))
    rw [hj,add,stable _ hn] at h
    rw [h] at hn
    contradiction
  · intro le
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le le
    rw [add,e,stable _ rfl]
    rfl


end ATL.Encoding.Listed.Wire.Pull.Project.Expand
