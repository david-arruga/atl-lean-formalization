import ATL.Model.Quotient

/-! A stable block may contain states whose legal actions have different
types and names. The quotient uses only the chosen representative's names. -/
namespace ATL.Checks.Quotient

def model : Model Unit Bool Unit where
  Action s _ := if s then Bool else Unit
  actionNonempty s _ := by
    cases s
    · exact ⟨()⟩
    · exact ⟨false⟩
  next s _ := s
  label _ _ := True

def partition : ATL.Model.StablePartition model (fun _ : Bool => PUnit.unit) where
  representative _ := false
  representative_block _ := rfl
  atoms := by intros; rfl
  forth := by
    intro s t _ C m
    classical
    let k : model.CoalitionMove C t := fun a _ => Classical.choice (model.actionNonempty t a)
    refine ⟨k, ?_⟩
    intro _ _
    obtain ⟨s', hs'⟩ := model.moveOutcome_nonempty C s m
    exact ⟨s', hs', rfl⟩
  back := by
    intro t s _ C m
    classical
    let k : model.CoalitionMove C s := fun a _ => Classical.choice (model.actionNonempty s a)
    refine ⟨k, ?_⟩
    intro _ _
    obtain ⟨t', ht'⟩ := model.moveOutcome_nonempty C t m
    exact ⟨t', ht', rfl⟩

example (f : Formula Unit Unit) :
    model.Satisfies f true ↔ partition.quotient.Satisfies f PUnit.unit :=
  partition.satisfies_iff f true

end ATL.Checks.Quotient
