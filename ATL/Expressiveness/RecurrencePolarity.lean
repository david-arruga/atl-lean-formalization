import ATL.Expressiveness.RecurrencePaths

/-! The other polarities are definable. A new path from an intermediate
state can be attached to a finite prefix of the original path. -/
namespace ATL.Recurrence
open CTL
variable {S : Type} {R : S → S → Prop} {s : S} {v w : Nat → S}

theorem suffix (h : PathFrom R s v) (i : Nat) :
    PathFrom R (v i) (fun j => v (i+j)) :=
  ⟨rfl, fun j => h.2 (i+j)⟩

theorem splice (h : PathFrom R s v) (i : Nat) (k : PathFrom R (v i) w) :
    ∃ u, PathFrom R s u ∧ ∀ j, i ≤ j → u j = w (j-i) := by
  let u := fun j => if j < i then v j else w (j-i)
  have tail : ∀ j, i ≤ j → u j = w (j-i) := fun j le => if_neg (by omega)
  have head (j) (le : j ≤ i) : u j = v j := by
    rcases Nat.eq_or_lt_of_le le with rfl | lt
    · rw [tail _ (Nat.le_refl _), Nat.sub_self, k.1]
    · exact if_pos lt
  refine ⟨u, ⟨(head 0 (Nat.zero_le _)).trans h.1, ?_⟩, tail⟩
  intro j
  by_cases lt : j < i
  · rw [head j (by omega), head (j+1) lt]; exact h.2 j
  · rw [tail j (by omega), tail (j+1) (by omega), show j+1-i = j-i+1 by omega]
    exact k.2 _

theorem existential_persistence (P : S → Prop) :
    (∃ v, PathFrom R s v ∧ EventuallyAlways P v) ↔
      ∃ v, PathFrom R s v ∧ ∃ i, ∃ w, PathFrom R (v i) w ∧ ∀ j, P (w j) := by
  constructor
  · rintro ⟨v, h, i, tail⟩
    exact ⟨v, h, i, _, suffix h i, fun j => tail _ (Nat.le_add_right i j)⟩
  · rintro ⟨v, h, i, w, k, all⟩
    obtain ⟨u, path, tail⟩ := splice h i k
    exact ⟨u, path, i, fun j ge => (tail j ge).symm ▸ all (j-i)⟩

theorem universal_recurrence (P : S → Prop) :
    (∀ v, PathFrom R s v → Often P v) ↔
      ∀ v, PathFrom R s v → ∀ i, ∀ w, PathFrom R (v i) w → ∃ j, P (w j) := by
  constructor
  · intro all v h i w k
    obtain ⟨u, path, tail⟩ := splice h i k
    obtain ⟨j, ge, hit⟩ := all u path i
    exact ⟨j-i, tail j ge ▸ hit⟩
  · intro all v h i
    obtain ⟨j, hit⟩ := all v h i _ (suffix h i)
    exact ⟨i+j, Nat.le_add_right i j, hit⟩

variable {Agent Atom : Type} (M : Model Agent S Atom) (p : Atom)
  (f : ATL.Formula Agent Atom) (t : S)

theorem grand_persistence :
    M.Enforces (fun _ => True) t (EventuallyAlways (M.Satisfies f)) ↔
      M.Satisfies (.eventually p (fun _ => True) (.always (fun _ => True) f)) t := by
  rw [M.satisfies_eventually_iff]
  refine (M.enforces_iff_pathQuantifier .somePath t _).trans
    (Iff.trans (existential_persistence _) ?_)
  refine Iff.trans ?_ (M.enforces_iff_pathQuantifier .somePath t _).symm
  exact exists_congr fun v => and_congr Iff.rfl (exists_congr fun i =>
    (M.enforces_iff_pathQuantifier .somePath (v i) (fun w => ∀ j, M.Satisfies f (w j))).symm)

theorem empty_recurrence :
    M.Enforces (fun _ => False) t (Often (M.Satisfies f)) ↔
      M.Satisfies (.always (fun _ => False) (.eventually p (fun _ => False) f)) t := by
  refine (M.enforces_iff_pathQuantifier .all t _).trans
    (Iff.trans (universal_recurrence _) ?_)
  rw [Model.Satisfies]
  refine Iff.trans ?_ (M.enforces_iff_pathQuantifier .all t _).symm
  apply forall_congr'
  intro v
  apply imp_congr Iff.rfl
  apply forall_congr'
  intro i
  rw [M.satisfies_eventually_iff]
  exact (M.enforces_iff_pathQuantifier .all _ _).symm

end ATL.Recurrence
