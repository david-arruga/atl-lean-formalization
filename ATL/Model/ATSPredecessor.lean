import ATL.Model.IndexedATS

/-! MC-011. Read the possible successors in LMO08 §2.3 literally.
A state must occur in every chosen set and in some proposal of
each other player. Intersecting only the chosen sets can leave
states that no completion can reach. -/
namespace ATL.IndexedATS
variable {A S P : Type} (M : IndexedATS A S P)

/-- Intersection, over players, of their menu unions. -/
def supported (s t : S) := ∀ a, ∃ i, M.allows s a i t

theorem supported_iff (s t : S) :
    M.supported s t ↔ ∃ j, M.resolve s j = t := by
  constructor
  · intro h
    let j := fun a => Classical.choose (h a)
    exact ⟨j,((M.singleton s j t).mp (fun a => Classical.choose_spec (h a))).symm⟩
  · rintro ⟨j,rfl⟩
    exact fun a => ⟨j a,(M.singleton s j _).mpr rfl a⟩

theorem response_supported (C : A → Prop) (s : S) (m : M.Proposal C s) (t : S) :
    M.response C s m t ↔ M.contains C s m t ∧ M.supported s t := by
  constructor
  · intro h
    obtain ⟨j,_,e⟩ := (M.response_iff C s m t).mp h
    exact ⟨h.1,(M.supported_iff s t).mpr ⟨j,e⟩⟩
  · rintro ⟨a,b⟩
    exact ⟨a,fun i _ => Classical.choose (b i),fun i _ => Classical.choose_spec (b i)⟩

theorem cpre_supported (C : A → Prop) (U : S → Prop) (s : S) :
    M.toModel.cpre C U s ↔
      ∃ m : M.Proposal C s, ∀ t, M.contains C s m t → M.supported s t → U t := by
  constructor
  · rintro ⟨m,h⟩
    refine ⟨m,fun t a b => ?_⟩
    obtain ⟨j,e,rfl⟩ := (M.response_iff C s m t).mp ((M.response_supported C s m t).mpr ⟨a,b⟩)
    exact h j e
  · rintro ⟨m,h⟩
    refine ⟨m,fun j e => ?_⟩
    have v := (M.response_iff C s m _).mpr ⟨j,e,rfl⟩
    exact h _ v.1 ((M.supported_iff _ _).mpr ⟨j,rfl⟩)

/-- The literal unfiltered inclusion in Algorithm 2. -/
def raw (C : A → Prop) (U : S → Prop) (s : S) :=
  ∃ m : M.Proposal C s, ∀ t, M.contains C s m t → U t

theorem raw_sound (C : A → Prop) (U : S → Prop) (s : S) :
    M.raw C U s → M.toModel.cpre C U s := by
  rintro ⟨m,h⟩
  exact (M.cpre_supported C U s).mpr ⟨m,fun t a _ => h t a⟩

/-- At fixed coalition the unfiltered test may use a different
witness to achieve the same guarantee. This criterion is exact. -/
theorem raw_exact (C : A → Prop) (s : S) :
    (∀ U, M.raw C U s ↔ M.toModel.cpre C U s) ↔
      ∀ m : M.Proposal C s, ∃ n : M.Proposal C s,
        ∀ t, M.contains C s n t → M.response C s m t := by
  constructor
  · intro h m
    exact (h (M.response C s m)).mpr ⟨m,fun j e =>
      (M.response_iff C s m _).mpr ⟨j,e,rfl⟩⟩
  · intro h U
    refine ⟨M.raw_sound C U s,?_⟩
    rintro ⟨m,v⟩
    obtain ⟨n,f⟩ := h m
    refine ⟨n,fun t e => ?_⟩
    obtain ⟨j,g,rfl⟩ := (M.response_iff C s m t).mp (f t e)
    exact v j g

/-- Including the empty coalition forces the domain of the
intersection to be the actual successor universe. -/
theorem raw_all (s : S) :
    (∀ C U, M.raw C U s ↔ M.toModel.cpre C U s) ↔ ∀ t, M.supported s t := by
  constructor
  · intro h t
    obtain ⟨m,e⟩ := (h (fun _ => False) (M.supported s)).mpr
      ⟨fun _ a => a.elim,fun j _ => (M.supported_iff _ _).mpr ⟨j,rfl⟩⟩
    exact e t fun _ a => a.elim
  · intro h C U
    refine ⟨M.raw_sound _ _ _,fun e => ?_⟩
    obtain ⟨m,u⟩ := (M.cpre_supported _ _ _).mp e
    exact ⟨m,fun t a => u t a (h t)⟩

end ATL.IndexedATS
