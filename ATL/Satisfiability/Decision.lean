import ATL.Satisfiability.CertificateSearch

namespace ATL.Satisfiability
variable {k p : Nat}

/-- A successful decision includes checkable evidence for its answer. -/
inductive Answer (base : Fin p) (f : InputFormula k p) where
  | model (w : CandidateSearch.Witness k p) (valid : w.2.accepts f = true)
  | refutation (c : Certificate k p) (valid : c.proves base (.neg f) = true)

private def step (base : Fin p) (f : InputFormula k p) (n : Nat) : Option (Answer base f) :=
  match hm : CandidateSearch.search f n with
  | some w => some (.model w ((w.2.accepts_iff f).mpr (CandidateSearch.search_sound hm)))
  | none =>
    match hc : CertificateSearch.search base f n with
    | some c => some (.refutation c (CertificateSearch.search_sound hc))
    | none => none

private theorem eventually_answers (players : 0 < k) (base : Fin p) (f : InputFormula k p) :
    ∃ b, ∀ n, b ≤ n → (step base f n).isSome = true := by
  classical
  by_cases sat : FiniteSatisfiable f.decode
  · obtain ⟨b,hb⟩ := CandidateSearch.search_complete f sat
    refine ⟨b, fun n hn => ?_⟩
    have hit := hb n hn
    unfold step
    split
    · rfl
    · rename_i miss
      simp [miss] at hit
  · obtain ⟨b,hb⟩ := CertificateSearch.search_complete players base f sat
    refine ⟨b, fun n hn => ?_⟩
    have hit := hb n hn
    unfold step
    split
    · rfl
    · split
      · rfl
      · rename_i miss
        simp [miss] at hit

/-- Search successive finite stages. The classical existence bound appears only in
the termination proof. Execution inspects successive stages starting at n. -/
private def loop (players : 0 < k) (base : Fin p) (f : InputFormula k p) (n : Nat) : Answer base f :=
  match h : step base f n with
  | some a => a
  | none => loop players base f (n+1)
termination_by (eventually_answers players base f).choose - n
decreasing_by
  have hn : n < (eventually_answers players base f).choose := by
    apply Nat.lt_of_not_ge
    intro ge
    have hit := (eventually_answers players base f).choose_spec n ge
    simp [h] at hit
  omega

/-- Decide finite satisfiability and return a model or a Hilbert refutation. -/
def solve (players : 0 < k) (base : Fin p) (f : InputFormula k p) : Answer base f :=
  let direct := Certificate.taut (.neg f)
  if h : direct.proves base (.neg f) = true then .refutation direct h
  else loop players base f 0

def check (players : 0 < k) (base : Fin p) (f : InputFormula k p) : Bool :=
  match solve players base f with
  | .model .. => true
  | .refutation .. => false

theorem check_correct (players : 0 < k) (base : Fin p) (f : InputFormula k p) :
    check players base f = true ↔ FiniteSatisfiable f.decode := by
  unfold check
  cases solve players base f with
  | model w valid => exact ⟨fun _ => ⟨_,w.2.game,w.2.root,(w.2.accepts_iff f).mp valid⟩, fun _ => rfl⟩
  | refutation c valid =>
    exact ⟨fun h => by contradiction, fun sat => False.elim (c.refutation_sound base f valid sat)⟩

/-- info: (true, false) -/
#guard_msgs in
#eval
  let atom : InputFormula 1 1 := .atom 0
  let contradiction := InputFormula.neg (.disj atom (.neg atom))
  (check (by decide) 0 atom, check (by decide) 0 contradiction)

end ATL.Satisfiability
