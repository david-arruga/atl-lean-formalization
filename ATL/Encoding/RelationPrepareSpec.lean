import ATL.Encoding.RelationPrepare

namespace ATL.Encoding.Listed.Relation.VM.Prepare
open Forward Validation

theorem terminal (K : Nat) (w : Word) :
    ∃ t, t ≤ budget K w.length ∧
      let S := (machine K).run t (.check (start K w))
      stopped S ∧
      (∀ j, j < t → stopped ((machine K).run j (.check (start K w))) = false) ∧
      (∀ b, S = .reject ↔ (limited K w b).1 = none) ∧
      (∀ l r m, S = .both l r m ↔
        ∃ z, w = pair.bits z ∧ z.left.players.val ≤ K ∧ legal z ∧
          l = prepared (source (lhs z)) ∧ r = prepared (source (rhs z)) ∧
          m = Physical.place z.mask.toList.reverse) := by
  obtain ⟨t,a,h⟩ := first K w
  refine ⟨t,a,?_⟩
  rw [h.eq]
  refine ⟨h.stop,h.live,fun b => ?_,fun l r m => ?_⟩
  · rw [← noAnswer,target]
    cases permitted K w <;> simp [answer]
  · constructor
    · unfold target
      cases e : permitted K w with
      | none => intro g; contradiction
      | some z =>
        obtain ⟨eq,hk,ok⟩ := (permitted_iff ..).mp e
        intro g
        cases g
        exact ⟨z,eq,hk,ok,rfl,rfl,rfl⟩
    · rintro ⟨z,eq,hk,ok,rfl,rfl,rfl⟩
      rw [target,(permitted_iff K w z).mpr ⟨eq,hk,ok⟩]
      rfl

end ATL.Encoding.Listed.Relation.VM.Prepare
