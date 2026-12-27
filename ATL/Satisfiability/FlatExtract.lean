import ATL.Satisfiability.FlatRealize

/-! Recover the first valuation before the universal choice. Combine singleton actions on the universal coordinates only. The final valuation can vary with that choice. -/
namespace ATL.Flat
open Formula
variable {k n : Nat} {S : Type}
variable (M : Model (Fin k) S (Fin (n+k))) (s : S)

theorem pick {i : Fin k} (h : M.Satisfies (own n i) s) (P : Prop) :
    ∃ a : M.Action s i, ∀ j, j i = a → (M.label (M.next s j) (Fin.natAdd n i) ↔ P) := by
  rw [own,Model.satisfies_conj,Model.satisfies_next_iff_cpre,Model.satisfies_next_iff_cpre] at h
  by_cases e : P
  · obtain ⟨m,g⟩ := h.1
    refine ⟨m i rfl,fun j a => ⟨fun _ => e,fun _ => g j ?_⟩⟩
    rintro _ rfl
    exact a
  · obtain ⟨m,g⟩ := h.2
    refine ⟨m i rfl,fun j a => iff_of_false (g j ?_) e⟩
    rintro _ rfl
    exact a

theorem common (t : ∀ i : Fin n, M.Satisfies (outer k i) s) :
    ∃ x : Fin n → Prop, ∀ j, M.label (M.next s j) =
      valuation x (fun i => M.label (M.next s j) (Fin.natAdd n i)) := by
  classical
  refine ⟨fun i => ∀ j, M.label (M.next s j) (i.castAdd k),fun j => ?_⟩
  funext i
  unfold valuation
  split
  · rename_i e
    let a : Fin n := ⟨i.val,e⟩
    change M.label (M.next s j) (a.castAdd k) = (∀ u, M.label (M.next s u) (a.castAdd k))
    apply propext
    rcases (outerSat M s a).mp (t a) with g|g
    · exact iff_of_true (g j) g
    · exact iff_of_false (g j) (fun h => g j (h j))
  · apply congrArg (M.label (M.next s j))
    apply Fin.ext
    simp
    omega

theorem extract {U : Fin k → Prop} {B : Form n k} (b : propOnly B)
    (h : M.Satisfies (reduce U B) s) : sentence U B := by
  classical
  obtain ⟨t,c,d⟩ := (conditions M s U B).mp h
  obtain ⟨x,g⟩ := common M s t
  refine ⟨x,fun y => ?_⟩
  let a := fun i => Classical.choose (pick M s (c i) (y i))
  obtain ⟨j,l,v⟩ := d (fun i _ => a i)
  have e := (propositional M _ B b).mp v
  rw [g j] at e
  exact ⟨_,fun i hi => Classical.choose_spec (pick M s (c i) (y i)) j (l i hi),e⟩

theorem equivalence (pos : 0 < k) {U : Fin k → Prop} {B : Form n k} (b : propOnly B) :
    sentence U B ↔ (reduce U B).TightSatisfiable := by
  refine ⟨realize pos b,fun h => ?_⟩
  obtain ⟨_,G,s,t⟩ := (tight pos U B).mp h
  exact extract G.toModel s b t

end ATL.Flat
