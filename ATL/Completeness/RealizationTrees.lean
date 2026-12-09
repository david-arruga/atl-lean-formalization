import ATL.Completeness.Realization

/-! Composition of finite witnesses for Lemmas 36–37. A winning child
supplies a tree actually realizing the eventuality at that child. All other
children can be leaves. Local obligations at the parent remain in force. -/
namespace ATL.LabelledTree
variable {n k : Nat} {L Atom : Type}

def WinningRoot (hk : 0 < k) (label : L → NormalForm (Fin n) Atom → Prop)
    (e : NormalForm (Fin n) Atom) (s : L) :=
  ∃ t : LabelledTree (Profile n k) L, t.root = s ∧ LocallyConsistent hk label t ∧
    Realizes hk label t e

private theorem attach (hk : 0 < k) (label : L → NormalForm (Fin n) Atom → Prop)
    (e : NormalForm (Fin n) Atom) (children : Profile n k → L) :
    ∃ b : Profile n k → LabelledTree (Profile n k) L, ∀ j,
      (b j).root = children j ∧ LocallyConsistent hk label (b j) ∧
        (WinningRoot hk label e (children j) → Realizes hk label (b j) e) := by
  classical
  have pick (j) : ∃ t : LabelledTree (Profile n k) L, t.root = children j ∧
      LocallyConsistent hk label t ∧ (WinningRoot hk label e (children j) → Realizes hk label t e) := by
    by_cases h : WinningRoot hk label e (children j)
    · obtain ⟨t, hr, hl, hw⟩ := h
      exact ⟨t, hr, hl, fun _ => hw⟩
    · exact ⟨.leaf _, rfl, trivial, False.elim ∘ h⟩
  exact ⟨fun j => (pick j).choose, fun j => (pick j).choose_spec⟩

theorem winning_until_now (hk : 0 < k) (label : L → NormalForm (Fin n) Atom → Prop)
    {s A φ ψ} (now : label s ψ) : WinningRoot hk label (.until false A φ ψ) s :=
  ⟨.leaf s, rfl, trivial, (realizes_until_leaf ..).mpr now⟩

theorem winning_negAlways_now (hk : 0 < k) (label : L → NormalForm (Fin n) Atom → Prop)
    {s A φ} (now : label s φ.dual) : WinningRoot hk label (.always true A φ) s :=
  ⟨.leaf s, rfl, trivial, (realizes_negAlways_leaf ..).mpr now⟩

theorem winning_until_step (hk : 0 < k) (label : L → NormalForm (Fin n) Atom → Prop)
    {s A φ ψ} (guard : label s φ) (children : Profile n k → L)
    (localStep : NormalForm.LocalConditions (MoveTable.game n k hk) none (label s)
      (fun j => label (children j)))
    (advance : ∃ m : Move A k, ∀ j, (MoveTable.game n k hk).Compatible A none m j →
      WinningRoot hk label (.until false A φ ψ) (children j)) :
    WinningRoot hk label (.until false A φ ψ) s := by
  obtain ⟨b, hb⟩ := attach hk label (.until false A φ ψ) children
  have roots : children = fun j => (b j).root := funext fun j => (hb j).1.symm
  subst children
  refine ⟨.fork s b, rfl, ⟨localStep, fun j => (hb j).2.1⟩, ?_⟩
  obtain ⟨m, hm⟩ := advance
  exact (realizes_until_fork ..).mpr (.inr ⟨guard, m, fun j hj => (hb j).2.2 (hm j hj)⟩)

theorem winning_negAlways_step (hk : 0 < k) (label : L → NormalForm (Fin n) Atom → Prop)
    {s A φ} (children : Profile n k → L)
    (localStep : NormalForm.LocalConditions (MoveTable.game n k hk) none (label s)
      (fun j => label (children j)))
    (advance : ∀ m : Move A k, ∃ j, (MoveTable.game n k hk).Compatible A none m j ∧
      WinningRoot hk label (.always true A φ) (children j)) :
    WinningRoot hk label (.always true A φ) s := by
  obtain ⟨b, hb⟩ := attach hk label (.always true A φ) children
  have roots : children = fun j => (b j).root := funext fun j => (hb j).1.symm
  subst children
  refine ⟨.fork s b, rfl, ⟨localStep, fun j => (hb j).2.1⟩, ?_⟩
  apply (realizes_negAlways_fork ..).mpr ∘ Or.inr
  intro m
  obtain ⟨j, hj, hw⟩ := advance m
  exact ⟨j, hj, (hb j).2.2 hw⟩

end ATL.LabelledTree
