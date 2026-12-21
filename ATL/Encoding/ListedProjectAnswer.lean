import ATL.Encoding.ListedProjectReader

namespace ATL.Encoding.Listed.Wire.Pull.Project.Model.Reader
open Forward Stack
variable {k p q : Nat}

def start (w : Word) := seek w 0

def time (x : Source) := 3*(source x).length+2+2*Model.time x

def halt (s : State) := s.pc == .active && stopped s.body.phase

theorem active (w : Word) (t : Nat) :
    run (3*w.length+2+t) (start w) =
      ⟨.active,atHead w (-1),after t (install (boot w))⟩ := by
  have act (s : Model.System) (n : Nat) :
      run n ⟨.active,atHead w (-1),s⟩ = ⟨.active,atHead w (-1),after n s⟩ := by
    induction n generalizing s with
    | zero => rfl
    | succ n ih => exact ih _
  rw [start,add,show 3*w.length+2 = w.length+1+(2*w.length+1) by omega,add,turn,add,
    backward _ _ (by omega)]
  simp only [copy,List.drop_zero,Int.natCast_zero,Int.zero_sub]
  exact act _ _

theorem fixed (s : State) (h : halt s = true) (n : Nat) : run n s = s := by
  rcases s with ⟨p,c,⟨a,t⟩⟩
  simp only [halt,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨rfl,h⟩ := h
  have e : a = .fetch .done := by
    cases a with
    | commit => contradiction
    | fetch m => cases m <;> first | contradiction | rfl
  subst a
  induction n with
  | zero => rfl
  | succ n ih => exact ih

theorem first (x : Source) (ok : x.Valid) :
    let a := start (source x)
    let t := time x
    halt (run t a) = true ∧ (∀ n, n < t → halt (run n a) = false) ∧
    (run t a).body.tapes.result = Physical.place (result x).reverse := by
  intro a t
  obtain ⟨h,f⟩ := physical x ok []
  rw [List.append_nil] at h f
  have pos : 0 < 2*Model.time x := by unfold Model.time; omega
  have live := Bool.eq_false_iff.mpr (mt (f (2*Model.time x-1)).mp (by omega))
  let i := 3*(source x).length+2+(2*Model.time x-1)
  have last : halt (run i a) = false := by
    unfold i a
    rw [active,halt]
    exact live
  have eq : run t a = ⟨.active,atHead (source x) (-1),install (final x [] .done)⟩ := by
    unfold t a time
    rw [active,h]
  refine ⟨by rw [eq]; rfl,?_,?_⟩
  · intro j lt
    apply Bool.eq_false_iff.mpr
    intro early
    obtain ⟨r,e⟩ := Nat.exists_eq_add_of_le (show j ≤ i by unfold t time at lt; unfold i; omega)
    rw [e,add,fixed _ early,early] at last
    contradiction
  · rw [eq,final,Project.push,List.append_nil]
    rfl

end ATL.Encoding.Listed.Wire.Pull.Project.Model.Reader
