import ATL.Complexity.SATWitnessPending

/-! A goal-free bank cannot bootstrap a witness by cycling.
For typed rows the pending case uses one implication per profile. -/
namespace ATL.Complexity.SATWitnessPass
open Encoding TypeElimination Voting SATWitnessLayers SATWitnessPending SATWitnessChildren

variable (x : FormulaInput) (e : Eventuality x.players x.atoms)
  (rs : List (SATSlotRule.Row x))

theorem noGoal (miss : ∀ i : Fin rs.length, e.goal ∉ rs[i.val]) (h : Nat) (i : Fin rs.length) :
    SATWitnessChildren.read (buffers x e rs h).1 i.val = false := by
  rw [layer]
  apply Bool.eq_false_iff.mpr
  intro yes
  have w := (Eventuality.layer_correct ..).mp yes
  clear yes
  induction w with
  | leaf _ goal => exact miss _ goal
  | branch _ _ ne _ _ _ ih =>
    have ex : ∃ v, v ∈ Eventuality.directions x.tree e := by
      cases t : Eventuality.directions x.tree e with
      | nil => simp [t] at ne
      | cons a l => exact ⟨a,by simp⟩
    obtain ⟨v,hv⟩ := ex
    exact ih v hv

def test (prev : Word) (i : Fin rs.length) :=
  decide (e.claim ∈ rs[i.val]) && (decide (e.goal ∈ rs[i.val]) ||
    (e.pending rs[i.val] && SATWitnessPending.all x e (child x rs prev i)))

theorem agrees (prev : Word) (i : Fin rs.length) (sub : ∀ a ∈ rs[i.val], a ∈ closure x.tree) :
    test x e rs prev i = update x e rs prev i := by
  unfold test update
  rw [SATWitnessPending.filter]
  cases h : e.pending rs[i.val] with
  | false => simp
  | true =>
    obtain ⟨j,eq⟩ := retained x e _ sub h
    simp [triggered x e j eq]

def answers (i : Fin rs.length) :=
  (rs[i.val].filterMap Eventuality.ofFormula).all fun ev => check x ev rs i

theorem witnesses (i : Fin rs.length) : answers x rs i = true ↔
    ∀ ev : Eventuality x.players x.atoms, ev.claim ∈ rs[i.val] →
      Eventuality.hasWitness x.tree ev rs i = true := by
  simp only [answers,List.all_eq_true,List.mem_filterMap,check,layer]
  constructor
  · intro h ev mem
    exact h ev ⟨_,mem,by cases ev <;> rfl⟩
  · rintro h ev ⟨a,mem,eq⟩
    have same : ev.claim = a := by
      cases a <;> simp [Eventuality.ofFormula] at eq
      all_goals first | subst ev; rfl | skip
      rename_i a
      cases a <;> simp at eq
      subst ev; rfl
    exact h ev (same.symm ▸ mem)

theorem passes (i : Fin rs.length) :
    (survivesNext x.tree rs[i.val] rs && answers x rs i) = TypeElimination.passes x.tree rs i := by
  apply Bool.eq_iff_iff.mpr
  rw [Bool.and_eq_true,witnesses,passes_iff]

end ATL.Complexity.SATWitnessPass
