import ATL.Encoding.ListedProjectRows

namespace ATL.Encoding.Listed.Wire.Pull.Project.Model
open Forward Stack
variable {k p q : Nat}

def source (x : Source) := frame.bits (prefixOf x)
def result (x : Source) := Bare.bits (Bare.projectGame x.target)
def head (x : Source) := pre x.players.val x.atoms.val x.states.val x.start
def time (x : Source) := headerTime x.players.val x.atoms.val x.states.val +
  elapsed x (List.finRange x.states.val) + 1

theorem input (x : Source) :
    source x = head x ++ raw x (List.finRange x.states.val) := by
  simp only [head,pre,List.append_assoc]
  rfl

theorem output (x : Source) (ok : x.Valid) :
    result x = head x ++ translated x (List.finRange x.states.val) := by
  rw [target x ok]
  simp only [head,pre,List.append_assoc,result,Bare.bits,Block.seq_bits]
  rfl

def final (x : Source) (w : Word) (m : Mode) : State :=
  (m,work w (push (result x) []) x.players.val x.atoms.val 0 (indexWidth x.states.val))

theorem before (x : Source) (ok : x.Valid) (w : Word) :
    run (headerTime x.players.val x.atoms.val x.states.val +
      elapsed x (List.finRange x.states.val)) (boot (source x ++ w)) = final x w .loop := by
  have t := rows x ok (List.finRange x.states.val) w (push (head x) [])
  dsimp only at t
  rw [List.length_finRange] at t
  rw [input,List.append_assoc,final,output x ok,push_append]
  exact join (header _ _ _ _ _) t

theorem stable (s : State) (h : s.1 = .done) (n : Nat) : run n s = s := by
  rcases s with ⟨p,d⟩
  change p = .done at h
  subst p
  induction n with
  | zero => rfl
  | succ n ih => exact ih

theorem first (x : Source) (ok : x.Valid) (w : Word) :
    run (time x) (boot (source x ++ w)) = final x w .done ∧
    ∀ n, (run n (boot (source x ++ w))).1 = .done ↔ time x ≤ n := by
  have h := before x ok w
  have e : run (time x) (boot (source x ++ w)) = final x w .done := join h (t := 1) rfl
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

end ATL.Encoding.Listed.Wire.Pull.Project.Model
