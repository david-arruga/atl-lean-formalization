import ATL.Model.CoalitionSimulation

/-! Indexed alternating transition systems (AHKV98, pp. 3–4).
Each index names a set of states. Repeated indices for the same set are
allowed. A resolver comes with its singleton-intersection specification.
No counting or effective enumeration assumption is used here. -/
namespace ATL

structure IndexedATS (Agent State Atom : Type) where
  Choice : State → Agent → Type
  available : ∀ s a, Nonempty (Choice s a)
  allows : (s : State) → (a : Agent) → Choice s a → State → Prop
  resolve : (s : State) → ((a : Agent) → Choice s a) → State
  singleton : ∀ s j t, (∀ a, allows s a (j a) t) ↔ t = resolve s j
  label : State → Atom → Prop

namespace IndexedATS
variable {Agent S T Atom : Type} (P : IndexedATS Agent S Atom)

def toModel : Model Agent S Atom where
  Action := P.Choice
  actionNonempty := P.available
  next := P.resolve
  label := P.label

abbrev Proposal (C : Agent → Prop) (s : S) :=
  (a : Agent) → C a → P.Choice s a

def contains (C : Agent → Prop) (s : S) (m : P.Proposal C s) (t : S) :=
  ∀ a (ha : C a), P.allows s a (m a ha) t

/-- Only responses from an actual complementary proposal count. -/
def response (C : Agent → Prop) (s : S) (m : P.Proposal C s) (t : S) :=
  P.contains C s m t ∧ ∃ n : P.Proposal (fun a => ¬ C a) s,
    P.contains (fun a => ¬ C a) s n t

theorem response_iff (C : Agent → Prop) (s : S) (m : P.Proposal C s) (t : S) :
    P.response C s m t ↔ P.toModel.moveOutcome C s m t := by
  classical
  constructor
  · rintro ⟨hm, n, hn⟩
    let j := fun a => if h : C a then m a h else n a h
    refine ⟨j, fun a ha => dif_pos ha, ((P.singleton s j t).mp ?_).symm⟩
    intro a
    by_cases h : C a
    · simpa only [j, dif_pos h] using hm a h
    · simpa only [j, dif_neg h] using hn a h
  · rintro ⟨j, hj, rfl⟩
    have all := (P.singleton s j (P.resolve s j)).mpr rfl
    refine ⟨fun a ha => ?_, fun a _ => j a, fun a _ => all a⟩
    rw [← hj a ha]
    exact all a

/-- Match a proposal before seeing the target response. -/
def Matches (Q : IndexedATS Agent T Atom) (R : S → T → Prop) (C : Agent → Prop) :=
  ∀ ⦃s t⦄, R s t → ∀ m : P.Proposal C s, ∃ k : Q.Proposal C t,
    ∀ v, Q.response C t k v → ∃ u, P.response C s m u ∧ R u v

theorem matches_iff (Q : IndexedATS Agent T Atom) (R : S → T → Prop) (C : Agent → Prop) :
    P.Matches Q R C ↔ P.toModel.MatchesFor Q.toModel.toGame R C := by
  unfold Matches Game.MatchesFor
  simp only [response_iff]
  rfl

theorem transfer (Q : IndexedATS Agent T Atom) {R : S → T → Prop}
    {F B : (Agent → Prop) → Prop} {f : Formula Agent Atom}
    (ok : f.SupportedBy F B)
    (atoms : ∀ ⦃s t⦄, R s t → ∀ p, P.label s p ↔ Q.label t p)
    (forth : ∀ C, F C → P.Matches Q R C)
    (back : ∀ C, B C → Q.Matches P (fun t s => R s t) C)
    {s t} (h : R s t) : P.toModel.Satisfies f s → Q.toModel.Satisfies f t :=
  ok.transfer (R := R) atoms (fun C hc => (P.matches_iff Q R C).mp (forth C hc))
    (fun C hc => (Q.matches_iff P _ C).mp (back C hc)) h

end IndexedATS
end ATL
