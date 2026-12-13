import ATL.Satisfiability.General

/-! The separation in Goranko and Shkatov (2009), §2.4.
A sole player controls the entire profile. One outside player can instead
control the next truth value. -/
namespace ATL.Examples.PlayerSupport
open Formula

/-- Neither next truth value of p is enforceable by the only named player. -/
def gap : Formula (Fin 1) (Fin 1) :=
  let p := Formula.atom 0
  let all := fun _ : Fin 1 => True
  conj (.neg (.next all p)) (.neg (.next all (.neg p)))

theorem not_tight : ¬ gap.TightSatisfiable := by
  have tight : ¬ gap.HasOutsider id := by
    rintro ⟨b, hb⟩
    exact hb b (.inl (.inl trivial)) rfl
  rw [tight_iff (i := id) (by decide) (fun _ _ _ _ e => e) tight, renamePlayers_id]
  rintro ⟨_, G, s, h⟩
  obtain ⟨noPos, noNeg⟩ := (G.toModel.satisfies_conj _ _ s).mp h
  let j := fun a => Classical.choice (G.toModel.actionNonempty s a)
  by_cases hp : G.label (G.transition s j) 0
  · exact noPos ((G.toModel.satisfies_next_iff_cpre ..).mpr
      ((G.toModel.cpre_all_iff ..).mpr ⟨j, hp⟩))
  · exact noNeg ((G.toModel.satisfies_next_iff_cpre ..).mpr
      ((G.toModel.cpre_all_iff ..).mpr ⟨j, hp⟩))

/-- The extra agent at index zero chooses the successor bit. -/
def outsideControl : FiniteCGS 2 2 1 where
  players_pos := by decide
  moveCount _ a := if a = 0 then 2 else 1
  moves_pos _ a := by split <;> decide
  transition _ j := j 0
  label s _ := s = 1

theorem general : gap.GenerallySatisfiable := by
  rw [general_iff_one_more]
  refine ⟨2, outsideControl, 0, ?_⟩
  let C := imagePlayers (Fin.succ : Fin 1 → Fin 2) (fun _ => True)
  let p : Formula (Fin 2) (Fin 1) := .atom 0
  have shift : C = (fun a => a ≠ 0) := by
    funext a
    cases a using Fin.cases <;> simp [C, imagePlayers, Fin.succ_ne_zero]
  change outsideControl.toModel.Satisfies (conj (.neg (.next C p)) (.neg (.next C (.neg p)))) 0
  rw [shift, Model.satisfies_conj]
  have reply (m : outsideControl.toModel.CoalitionMove (fun a => a ≠ 0) 0) (t : Fin 2) :
      outsideControl.toModel.moveOutcome (fun a => a ≠ 0) 0 m t := by
    let j : (a : Fin 2) → outsideControl.toModel.Action 0 a :=
      fun a => if h : a = 0 then h.symm ▸ (show outsideControl.toModel.Action 0 0 from t)
               else m a h
    exact ⟨j, fun a ha => by simp [j, ha], rfl⟩
  constructor
  · intro h
    obtain ⟨m, hm⟩ := (outsideControl.toModel.satisfies_next_iff_cpre ..).mp h
    obtain ⟨j, agree, step⟩ := reply m 0
    have hit := hm j agree
    rw [step] at hit
    exact (by decide : (0 : Fin 2) ≠ 1) hit
  · intro h
    obtain ⟨m, hm⟩ := (outsideControl.toModel.satisfies_next_iff_cpre ..).mp h
    obtain ⟨j, agree, step⟩ := reply m 1
    have hit := hm j agree
    rw [step] at hit
    exact hit rfl

theorem separation : gap.GenerallySatisfiable ∧ ¬ gap.TightSatisfiable :=
  ⟨general, not_tight⟩

end ATL.Examples.PlayerSupport
