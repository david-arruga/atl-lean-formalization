import ATL.Model.CoalitionRounds

namespace ATL.Model.Refinement
variable {Agent Atom S T : Type}
variable (M : Model Agent S Atom) (N : Model Agent T Atom)
variable (F B : (Agent → Prop) → Prop)

theorem flip_inclusion (s t) :
    M.NextInclusion N F B s t ↔ N.NextInclusion M B F t s := by
  constructor
  · intro h f ok yes
    obtain ⟨g,hg,e⟩ := Formula.opposite_next ok
    exact Classical.byContradiction fun no => (e _ _).mp (h g hg ((e _ _).mpr no)) yes
  · intro h f ok yes
    obtain ⟨g,hg,e⟩ := Formula.opposite_next ok
    exact Classical.byContradiction fun no => (e _ _).mp (h g hg ((e _ _).mpr no)) yes

/-- Finite successor images suffice. There need not be finitely
many strategies, coalitions, actions or atoms. -/
theorem inclusion_closed (a : M.ImageFinite) (b : N.ImageFinite) :
    Closed M N F B (M.NextInclusion N F B) where
  agree {_ _} h := (inclusion_forward M N F B a b).atoms h
  forth := (inclusion_forward M N F B a b).forth
  back C hc := by
    have e : (fun t s => M.NextInclusion N F B s t) = N.NextInclusion M B F := by
      funext t s
      exact propext (flip_inclusion M N F B s t)
    rw [e]
    exact (inclusion_forward N M B F b a).forth C hc

theorem inclusion_iff (a : M.ImageFinite) (b : N.ImageFinite) (s t) :
    M.NextInclusion N F B s t ↔ ∃ R, Closed M N F B R ∧ R s t := by
  refine ⟨fun h => ⟨_,inclusion_closed M N F B a b,h⟩,?_⟩
  rintro ⟨R,c,h⟩ f ok
  exact (Formula.supported_next ok).2.transfer c.agree c.forth c.back h

/-- The same inclusion already decides the whole classical fragment
with the indicated polarity restrictions, including always and until. -/
theorem next_suffices (a : M.ImageFinite) (b : N.ImageFinite) (s t) :
    M.NextInclusion N F B s t ↔
      ∀ f, Formula.SupportedBy F B f → M.Satisfies f s → N.Satisfies f t := by
  constructor
  · intro h f ok
    obtain ⟨_,c,r⟩ := (inclusion_iff M N F B a b s t).mp h
    exact ok.transfer c.agree c.forth c.back r
  · exact fun h f ok => h f (Formula.supported_next ok).2

variable {q r : Nat} (G : Model Agent (Fin q) Atom) (H : Model Agent (Fin r) Atom)

theorem inclusion_round (s t) :
    round G H F B (q*r) s t ↔ G.NextInclusion H F B s t :=
  (finite F B G H s t).trans
    (inclusion_iff G H F B (Game.imageFinite_fin _) (Game.imageFinite_fin _) s t).symm

variable (P : IndexedATS Agent S Atom) (Q : IndexedATS Agent T Atom)

/-- One family for positive strategic occurrences, the other for
negative occurrences. The relation is always oriented from P to Q. -/
theorem indexed_inclusion (a : P.toModel.ImageFinite) (b : Q.toModel.ImageFinite) (s t) :
    P.toModel.NextInclusion Q.toModel F B s t ↔
      ∃ R : S → T → Prop, R s t ∧
        (∀ ⦃u v⦄, R u v → ∀ p, P.label u p ↔ Q.label v p) ∧
        (∀ C, F C → P.Matches Q R C) ∧
        (∀ C, B C → Q.Matches P (fun v u => R u v) C) := by
  rw [inclusion_iff _ _ _ _ a b]
  constructor
  · rintro ⟨R,c,h⟩
    exact ⟨R,h,c.agree,fun C f => (P.matches_iff Q R C).mpr (c.forth C f),
      fun C g => (Q.matches_iff P _ C).mpr (c.back C g)⟩
  · rintro ⟨R,h,e,f,g⟩
    exact ⟨R,⟨e,fun C k => (P.matches_iff Q R C).mp (f C k),
      fun C k => (Q.matches_iff P _ C).mp (g C k)⟩,h⟩

end ATL.Model.Refinement
