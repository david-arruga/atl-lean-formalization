import ATL.Satisfiability.HintikkaNext

/-! GS09 Lemma 5.2. Keep the actual supplied witnesses. The input of a
co-A' move is a move of A', which contains every active coalition. -/
namespace ATL.Hintikka
variable {A S I P : Type} (G : Game A S) (s : S) (C : I → A → Prop)
    (disjoint : ∀ i j a, C i a → C j a → i = j)
    (moves : ∀ i, G.CoalitionMove (C i) s)

include disjoint in
theorem fuse :
    ∃ j, ∀ i, G.Compatible (C i) s (moves i) j := by
  classical
  let j (a : A) : G.Action s a :=
    if h : ∃ i, C i a then moves h.choose a h.choose_spec
    else Classical.choice (G.actionNonempty s a)
  refine ⟨j,fun i a b => ?_⟩
  have h : ∃ r, C r a := ⟨i,b⟩
  have eq := disjoint h.choose i a h.choose_spec b
  unfold j
  rw [dif_pos h]
  cases eq
  rfl

include disjoint in
theorem fuse_reply (B : A → Prop) (sub : ∀ i a, C i a → B a) (c : G.CompletionMove B s) :
    ∃ m, ∀ i, G.Compatible (C i) s (moves i) (c m).val := by
  obtain ⟨j,k⟩ := fuse G s C disjoint moves
  let m : G.CoalitionMove B s := fun a _ => j a
  exact ⟨m,fun i a b => ((c m).property a (sub i a b)).trans (k i a b)⟩

include disjoint in
theorem common_outcome (B : A → Prop) (sub : ∀ i a, C i a → B a)
    (c : G.CompletionMove B s) (Q : I → S → Prop) (R : S → Prop)
    (pos : ∀ i j, G.Compatible (C i) s (moves i) j → Q i (G.next s j))
    (counter : ∀ m, R (G.next s (c m).val)) :
    ∃ m, (∀ i, G.moveOutcome (C i) s (moves i) (G.next s (c m).val)) ∧
      (∀ i, Q i (G.next s (c m).val)) ∧ R (G.next s (c m).val) := by
  obtain ⟨m,h⟩ := fuse_reply G s C disjoint moves B sub c
  exact ⟨m,fun i => ⟨_,h i,rfl⟩,fun i => pos i _ (h i),counter m⟩

namespace Tableau.Order
variable {n : Nat} {D : SetOf (Fin n) P} (o : Order D)

/-- Local preservation for every profile, including profiles that have
no selected negative formula or no requests at all. -/
theorem next_model (M : Model (Fin n) S P) (s : S) (h : Sub D (extended M s))
    (p : P) (v : o.Profile) :
    ∃ j, Sub (o.prestate p v) (extended M (M.next s j)) := by
  let L := extended M
  let T := of_model M
  let J := {i : o.Low // o.fires v i}
  let C (i : J) := o.owner i.val
  have dis (i k : J) (a) (b : C i a) (d : C k a) : i = k :=
    Subtype.ext (unique_owner i.property k.property b d)
  have ability (i : J) := T.next s _ _ (h _ (o.low_mem i.val))
  let m (i : J) := (ability i).choose
  have cover : ∃ j, Sub (o.bodies v) (L (M.next s j)) := by
    by_cases active : ∃ q, o.selects v q
    · obtain ⟨q,z⟩ := active
      obtain ⟨c,r⟩ := T.counter s _ _ (h _ (o.high_mem q).1)
      obtain ⟨u,b⟩ := fuse_reply M.toGame s C dis m (o.challenged q)
        (fun i _ w => contained i.property z w) c
      refine ⟨(c u).val,?_⟩
      rintro f (⟨i,e,rfl⟩|⟨k,e,rfl⟩)
      · exact (ability ⟨i,e⟩).choose_spec _ (b ⟨i,e⟩)
      · have eq := unique_selected e z
        subst k
        exact r u
    · obtain ⟨j,b⟩ := fuse M.toGame s C dis m
      refine ⟨j,?_⟩
      rintro f (⟨i,e,rfl⟩|⟨k,e,rfl⟩)
      · exact (ability ⟨i,e⟩).choose_spec _ (b ⟨i,e⟩)
      · exact (active ⟨k,e⟩).elim
  obtain ⟨j,b⟩ := cover
  refine ⟨j,?_⟩
  rintro f (e|⟨_,rfl⟩)
  · exact b f e
  · rw [extended,top,core,M.satisfies_imp]
    exact id

end Tableau.Order
end ATL.Hintikka
