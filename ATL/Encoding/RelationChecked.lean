import ATL.Encoding.RelationFault

namespace ATL.Encoding.Listed.Wire.Pull.Project.Model.Checked

def finalMode : Mode → Bool
  | .done | .fault => true
  | _ => false

def endPhase : Phase → Bool
  | .fetch m => finalMode m
  | _ => false

/-- Keep the existing translation program and intercept a fault before
it can enter the idle fault cycle. -/
def tick (s : System) := if endPhase s.phase then s else pulse s

def drive : Nat → System → System
  | 0,s => s
  | n+1,s => drive n (tick s)

theorem plus (n m : Nat) (s : System) : drive (n+m) s = drive m (drive n s) := by
  induction n generalizing s with
  | zero => rw [Nat.zero_add]; rfl
  | succ n ih => rw [Nat.succ_add,drive,drive,ih]

theorem fixed (s : System) (h : endPhase s.phase) (n : Nat) : drive n s = s := by
  induction n with
  | zero => rfl
  | succ n ih => rw [drive,tick,if_pos h,ih]

theorem two (s : State) : tick (tick (install s)) = install (step s) := by
  by_cases h : finalMode s.1 = true
  · have eq : step s = s := by
      obtain ⟨p,d⟩ := s
      cases p <;> first | contradiction | rfl
    have e : endPhase (install s).phase = true := h
    rw [eq]; exact fixed _ e 2
  · have a : s.1 ≠ .done := by intro e; rw [e] at h; contradiction
    have b : endPhase (pulse (install s)).phase = false := by
      simp only [pulse,install,beq_iff_eq,a,if_false,endPhase]
    have c : ¬endPhase (install s).phase = true := h
    rw [tick,tick,if_neg c,b,if_neg (by decide),double]

theorem evenRun (s : State) (n : Nat) : drive (2*n) (install s) = install (run n s) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => rw [Nat.mul_succ,drive,drive,two,ih,run]

theorem earliest (s : System) (n : Nat) (h : endPhase (drive n s).phase) :
    ∃ t, t ≤ n ∧ drive t s = drive n s ∧ ∀ j, j < t → endPhase (drive j s).phase = false := by
  induction n with
  | zero => exact ⟨0,by omega,rfl,by intro j hj; omega⟩
  | succ n ih =>
    cases a : endPhase (drive n s).phase with
    | true =>
      obtain ⟨t,b,c,d⟩ := ih a
      exact ⟨t,by omega,by rw [plus n 1,fixed _ a,c],d⟩
    | false =>
      refine ⟨n+1,by omega,rfl,?_⟩
      intro j lt
      cases e : endPhase (drive j s).phase with
      | false => rfl
      | true =>
        rw [← Nat.add_sub_of_le (show j ≤ n by omega),plus,fixed _ e,e] at a
        contradiction

def start (x : Source) := install (boot (source x))

def Answer (x : Source) (s : System) :=
  (x.Valid ∧ s = install (final x [] .done)) ∨ (¬ x.Valid ∧ s.phase = .fetch .fault)

theorem verdict (x : Source) :
    Answer x (drive (2*time x) (start x)) := by
  rw [start,evenRun]
  by_cases ok : x.Valid
  · have h := (first x ok []).1
    rw [List.append_nil] at h
    exact .inl ⟨ok,congrArg install h⟩
  · have h := invalid x ok []
    rw [List.append_nil] at h
    exact .inr ⟨ok,congrArg Phase.fetch h⟩

theorem halts (x : Source) :
    ∃ t, t ≤ 2*time x ∧ Answer x (drive t (start x)) ∧
      ∀ j, j < t → endPhase (drive j (start x)).phase = false := by
  have a := verdict x
  have b : endPhase (drive (2*time x) (start x)).phase := by
    rcases a with ⟨_,h⟩ | ⟨_,h⟩ <;> rw [h] <;> rfl
  obtain ⟨t,e,f,g⟩ := earliest _ _ b
  exact ⟨t,e,f.symm ▸ a,g⟩

end ATL.Encoding.Listed.Wire.Pull.Project.Model.Checked
