import ATL.Expressiveness.AMCStrictness

/-! Binding tests for the positive-normal-form criterion in AHK02 §6.1. -/
namespace ATL.Checks.AMC
open ATL.AMC

abbrev Term := ATL.AMC Unit Unit
def A (_ : Unit) := True

def repeated : Term := .mu (.disj (.atom ()) (.mu (.disj (.var 1) (.dia A (.var 0)))))
def crossed : Term := .nu (.mu (.disj (.conj (.atom ()) (.var 1)) (.dia A (.var 0))))
def restored : Term := .nu (.mu (.nu (.var 2)))
def localOnly : Term := .nu (.mu (.var 0))

theorem same_kind : repeated.AFSentence :=
  ⟨trivial, ⟨.least, rfl, rfl⟩, .least, rfl⟩

theorem closed_but_crossed : crossed.Scoped 0 ∧ ¬ crossed.AFSentence := by
  refine ⟨⟨⟨trivial, by exact Nat.lt_succ_self 1⟩, Nat.zero_lt_succ _⟩, ?_⟩
  intro h
  obtain ⟨k, a, b⟩ := h.1.2
  exact Kind.noConfusion (show Kind.least = Kind.greatest from a.symm.trans b)

theorem crossing_stays_forbidden : ¬ restored.AFSentence := by
  rintro ⟨k, a, b, _⟩
  exact Kind.noConfusion (show Kind.greatest = Kind.least from a.symm.trans b)

theorem shadowed : localOnly.AFSentence := ⟨.least, rfl⟩

theorem free_index : ¬ (mu (.var 1) : Term).AFSentence := by
  rintro ⟨_, _, bad⟩
  exact bad

def nested : Formula Unit Unit := .neg (.always A (.until A (.atom ()) (.always A (.atom ()))))

theorem nested_shape :
    nested.toAMC = .mu (.disj
      (.nu (.conj (.mu (.disj (.negAtom ()) (.box A (.var 0))))
        (.disj (.negAtom ()) (.box A (.var 0)))))
      (.box A (.var 0))) := rfl

theorem independent : nested.toAMC.AFSentence ∧ nested.toAMC.Scoped 0 :=
  ⟨nested.toAMC_af, nested.toAMC_af.closed⟩

theorem open_var (ρ : Env Bool) (M : Model Unit Bool Unit) (s : Bool) :
    eval M (.var 0) ρ s ↔ ρ 0 s := Iff.rfl

end ATL.Checks.AMC
