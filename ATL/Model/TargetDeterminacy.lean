import ATL.Model.ComplementTest
import ATL.Model.DeterminedSimulation

/-! Turn-based control on the target alone does not suffice.
The source is still the diagonal game. Discard its opponent's
irrelevant row choice in the column-labelled target. -/
namespace ATL.FixedCoalitionTest

def target : Model Bool State Unit where
  Action _ a := Fin (if a then 2 else 1)
  actionNonempty _ a := ⟨⟨0,by split <;> decide⟩⟩
  next s j := step s false ((j true).val == 1)
  label s _ := value false s = true

theorem turns : target.TurnBased := by
  intro s
  refine ⟨true,?_⟩
  intro a ne
  cases a
  · exact inferInstanceAs (Subsingleton (Fin 1))
  · contradiction

theorem to_target :
    (model true).SimulationFor target (· = A) (fun u v => rel v u) where
  atoms {_ _} h p := (labels h p).symm
  forth := by
    rintro _ rfl s t h m
    refine ⟨fun a _ => ⟨0,by split <;> decide⟩,?_⟩
    rintro _ ⟨j,_,rfl⟩
    let l := (j true).val == 1
    let i := m false rfl
    obtain ⟨k,g⟩ := (both_rows h).2 i
    obtain ⟨u,r⟩ := g l
    refine ⟨step s i u,⟨fun a => if a then u else i,?_,rfl⟩,?_⟩
    · intro a ha
      cases ha
      rfl
    · change rel (step t false l) (step s i u)
      cases t
      · exact r
      · exact r

theorem target_wins : target.Satisfies query none := by
  unfold query
  rw [Model.satisfies_next_iff_cpre]
  refine ⟨fun a _ => ⟨0,by split <;> decide⟩,fun j h => ?_⟩
  change (!((j true).val == 1)) = true
  rw [h true (by unfold complement A; decide)]
  rfl

theorem wrong_side :
    target.TurnBased ∧
    (model true).PositiveTheory target (· = A) none none ∧
    ¬ (model true).NextInclusion target (· = A) (· = complement) none none := by
  refine ⟨turns,to_target.preserves _ _ _ dual_failure.1,fun inc => ?_⟩
  have no := inc _ normal dual_failure.2.2.1
  apply no
  change target.Satisfies (.next complement (.neg (.neg (.atom ())))) none
  rw [Model.satisfies_next_iff_cpre]
  have e : target.Satisfies (.neg (.neg (.atom ()))) = target.Satisfies (.atom ()) :=
    funext fun _ => propext Classical.not_not
  rw [e]
  exact (target.satisfies_next_iff_cpre ..).mp target_wins

end ATL.FixedCoalitionTest
