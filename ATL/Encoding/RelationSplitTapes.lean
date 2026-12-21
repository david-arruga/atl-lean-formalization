import ATL.Encoding.RelationSplit

namespace ATL.Encoding.Listed.Relation.Validation.Split
open Forward.Stack Forward.Physical

inductive Phase where
  | fetch (m : Mode)
  | commit (m : Mode) (ops : Bank Forward.Stack.Op)

structure System where
  phase : Phase
  tapes : Bank Tape

def stopped : Phase → Bool
  | .fetch .ready => true
  | _ => false

def pulse (s : System) : System :=
  let h := readAll s.tapes
  match s.phase with
  | .fetch p =>
    if p == .ready then s else
    let c := rule p h
    ⟨.commit c.1 c.2,zipBank move s.tapes (zipBank beginOp c.2 h)⟩
  | .commit p cmd => ⟨.fetch p,zipBank move s.tapes (zipBank endOp cmd h)⟩

def install (s : State) : System := ⟨.fetch s.1,mapBank place s.2⟩

theorem double (s : State) : pulse (pulse (install s)) = install (step s) := by
  by_cases h : s.1 = .ready
  · have a : step s = s := by obtain ⟨p,d⟩ := s; change p = .ready at h; subst p; rfl
    rw [a]
    simp [pulse,install,h]
  · have g := parallel s.2 (rule s.1 (Forward.Stack.top s.2)).2
    dsimp only at g
    rw [read_place] at g
    simp only [pulse,install,beq_iff_eq,h,if_false,read_place,step,g]

def after : Nat → System → System
  | 0,s => s
  | n+1,s => after n (pulse s)

theorem even (s : State) (n : Nat) : after (2*n) (install s) = install (run n s) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => rw [Nat.mul_succ,after,after,double,ih,run]

theorem plus (n k : Nat) (s : System) : after (n+k) s = after k (after n s) := by
  induction n generalizing s with
  | zero => rw [Nat.zero_add]; rfl
  | succ n ih => rw [Nat.succ_add,after,after,ih]

theorem fixed (s : System) (h : stopped s.phase) (n : Nat) : after n s = s := by
  have a : pulse s = s := by
    obtain ⟨p,d⟩ := s
    cases p with
    | commit => contradiction
    | fetch m => cases m <;> first | contradiction | rfl
  induction n with
  | zero => rfl
  | succ n ih => rw [after,a,ih]

theorem first (z : Instance) :
    ∃ t, t ≤ 6*(pair.bits z).length+6 ∧
      after t (install (boot (Reader.stackImage z))) = install (finish z) ∧
      ∀ j, j < t → stopped (after j (install (boot (Reader.stackImage z)))).phase = false := by
  let s := install (boot (Reader.stackImage z))
  have a : after (2*cost z) s = install (finish z) :=
    (even _ _).trans (congrArg install (splitRun z))
  have aux (n : Nat) (e : after n s = install (finish z)) :
      ∃ t, t ≤ n ∧ after t s = install (finish z) ∧
        ∀ j, j < t → stopped (after j s).phase = false := by
    induction n with
    | zero => exact ⟨0,by omega,e,by intro j h; omega⟩
    | succ n ih =>
      by_cases prev : after n s = install (finish z)
      · obtain ⟨t,h,g,k⟩ := ih prev
        exact ⟨t,by omega,g,k⟩
      refine ⟨n+1,by omega,e,?_⟩
      intro j hj
      cases h : stopped (after j s).phase with
      | false => rfl
      | true =>
        have r := fixed _ h (n+1-j)
        rw [← plus,Nat.add_sub_of_le (Nat.le_of_lt hj),e] at r
        exact False.elim (prev (by rw [← Nat.add_sub_of_le (show j ≤ n by omega),plus,fixed _ h,r]))
  obtain ⟨t,h,g,k⟩ := aux _ a
  exact ⟨t,by have := cost_le z; omega,g,k⟩

end ATL.Encoding.Listed.Relation.Validation.Split
