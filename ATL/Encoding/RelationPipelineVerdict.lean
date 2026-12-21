import ATL.Encoding.RelationPipelineClock

/-! The observable answer is one scanned bit or rejection. Neither
decoding nor the functional comparator is used as a driver transition. -/
namespace ATL.Encoding.Listed.Relation.VM.Pipeline
open Forward Validation

variable (K : Nat) (back : Bool) (w : Word)

theorem stable : (machine K back).tick (target K back w) = target K back w := by
  unfold target
  cases permitted K w <;> rfl

theorem observed : result (target K back w) = (limited K w back).1 := by
  unfold target
  cases e : permitted K w with
  | none => exact ((noAnswer ..).mp e).symm
  | some z =>
    obtain ⟨eq,hk,ok⟩ := (permitted_iff ..).mp e
    have g : result (finish (K := K) (back := back) z) = some (decision z back) := by
      change Physical.scan (Physical.place [decision z back]) = _
      rw [Physical.top]
      rfl
    rw [g]
    exact ((limited_iff ..).mpr ⟨z,eq,hk,ok,semantic z back ok⟩).symm

def finalState := (machine K back).run (budget K w.length) (start K back w)

theorem completed : finalState K back w = target K back w := by
  obtain ⟨_,le,h⟩ := first K back w
  exact h.later (stable K back w) le

theorem terminal :
    ∃ t, t ≤ budget K w.length ∧
      let S := (machine K back).run t (start K back w)
      stopped S ∧ (∀ j, j < t → stopped ((machine K back).run j (start K back w)) = false) ∧
      (S = .reject ↔ ¬ ∃ z, w = pair.bits z ∧ z.left.players.val ≤ K ∧ legal z) ∧
      result S = (limited K w back).1 := by
  obtain ⟨t,a,h⟩ := first K back w
  refine ⟨t,a,?_⟩
  rw [h.eq]
  refine ⟨h.stop,h.live,?_,observed K back w⟩
  simp only [← permitted_iff,target]
  cases permitted K w <;> simp [finish]

theorem decides (b : Bool) :
    result (finalState K back w) = some b ↔
      ∃ z, w = pair.bits z ∧ z.left.players.val ≤ K ∧
        ∃ ok : legal z, (b = true ↔ Related z back ok) := by
  rw [completed,observed,limited_iff]

end ATL.Encoding.Listed.Relation.VM.Pipeline
