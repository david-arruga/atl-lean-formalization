import ATL.Satisfiability.FlatBlocks

/-! At one state, unpack the conjunction and the negated next requirement. Every universal choice has a good completion. -/
namespace ATL.Flat
open Formula
variable {k n : Nat} {S : Type}
variable (M : Model (Fin k) S (Fin (n+k))) (s : S)

theorem allSat (a : Fin (n+k)) (xs : List (Form n k)) :
    M.Satisfies (conjunction a xs) s ↔ ∀ f ∈ xs, M.Satisfies f s := by
  induction xs with
  | nil => simp [conjunction]
  | cons f xs ih =>
    change M.Satisfies (conj f (conjunction a xs)) s ↔ _
    simp [ih]

theorem outerSat (i : Fin n) : M.Satisfies (outer k i) s ↔
    (∀ j, M.label (M.next s j) (i.castAdd k)) ∨ (∀ j, ¬M.label (M.next s j) (i.castAdd k)) := by
  change M.Satisfies (.next _ _) s ∨ M.Satisfies (.next _ _) s ↔ _
  rw [Model.satisfies_next_iff_cpre,Model.satisfies_next_iff_cpre]
  constructor
  · rintro (⟨m,h⟩|⟨m,h⟩)
    · exact Or.inl fun j => h j (fun _ e => e.elim)
    · exact Or.inr fun j => h j (fun _ e => e.elim)
  · rintro (h|h)
    · exact Or.inl ⟨fun _ e => e.elim,fun j _ => h j⟩
    · exact Or.inr ⟨fun _ e => e.elim,fun j _ => h j⟩

theorem dual (U : Fin k → Prop) (B : Form n k) :
    M.Satisfies (.neg (.next U (.neg B))) s ↔
    ∀ m : M.CoalitionMove U s, ∃ j, M.Compatible U s m j ∧ M.Satisfies B (M.next s j) := by
  change (¬M.Satisfies (.next U (.neg B)) s) ↔ _
  rw [Model.satisfies_next_iff_cpre]
  simp only [Game.cpre,not_exists,Classical.not_forall,exists_prop,Model.Satisfies,Classical.not_not]

theorem conditions (U : Fin k → Prop) (B : Form n k) :
    M.Satisfies (reduce U B) s ↔
      (∀ i : Fin n, M.Satisfies (outer k i) s) ∧ (∀ i : Fin k, M.Satisfies (own n i) s) ∧
      ∀ m : M.CoalitionMove U s, ∃ j, M.Compatible U s m j ∧ M.Satisfies B (M.next s j) := by
  simp [reduce,allSat,dual]

end ATL.Flat
