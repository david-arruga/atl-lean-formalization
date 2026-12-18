import ATL.Model.PlayableModel
import ATL.Completeness.FiniteModel

/-! GJT13 Remark 2, specialized to the original ATL calculus.
No representation of arbitrary playable powers by a game is assumed. -/
namespace ATL
open Formula
namespace PlayableModel
variable {Agent S Atom : Type} (M : PlayableModel Agent S Atom)

theorem prop_eval (f : Formula Agent Atom) (s : S) :
    propEval (fun g => M.sat g s) f ↔ M.sat f s := by
  induction f with
  | neg _ ih => exact not_congr ih
  | disj _ _ ih jh => exact or_congr ih jh
  | atom | next | always | «until» => rfl

theorem conj_eq (f g : Formula Agent Atom) :
    M.sat (conj f g) = (fun s => M.sat f s ∧ M.sat g s) := by
  funext s
  classical
  simp [conj, sat]

theorem imp_eq (f g : Formula Agent Atom) :
    M.sat (imp f g) = (fun s => M.sat f s → M.sat g s) := by
  funext s
  apply propext
  change (¬ M.sat f s ∨ M.sat g s) ↔ _
  constructor
  · exact fun h x => h.resolve_left (fun hn => hn x)
  · intro h
    exact (Classical.em (M.sat f s)).elim (fun x => .inr (h x)) Or.inl

theorem equiv_iff (f g : Formula Agent Atom) (s : S) :
    M.sat (equiv f g) s ↔ (M.sat f s ↔ M.sat g s) := by
  rw [equiv, M.conj_eq, M.imp_eq, M.imp_eq]
  exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.mp, h.mpr⟩⟩

end PlayableModel

theorem Derivable.sound_playable {Agent S Atom : Type} {p : Atom} {f : Formula Agent Atom}
    (d : Derivable p f) (M : PlayableModel Agent S Atom) : ∀ s, M.sat f s := by
  induction d with
  | taut f h => exact fun s => (M.prop_eval f s).mp (h _)
  | bottom A =>
    intro s h
    obtain ⟨u, hu⟩ := (M.laws s).nonempty (A := A) (X := M.sat (falsity p)) h
    exact hu (Classical.em _)
  | top A =>
    exact fun s => (M.laws s).mono (fun _ _ => Classical.em _) ((M.laws s).safe A)
  | grand f =>
    rw [M.imp_eq]
    exact fun s => (M.laws s).maximal (M.sat f)
  | superadd A B f g hd =>
    rw [M.imp_eq, M.conj_eq]
    intro s h
    rw [PlayableModel.sat, M.conj_eq]
    exact (M.laws s).combine hd h.1 h.2
  | fpAlways A f =>
    intro s
    apply (M.equiv_iff ..).mpr
    rw [M.conj_eq]
    exact M.always_unfold A (M.sat f) s
  | gfp A f θ =>
    rw [M.imp_eq, Formula.everywhere, Formula.everywhere]
    intro s
    rw [PlayableModel.sat, PlayableModel.sat, M.imp_eq, M.imp_eq, M.conj_eq]
    exact M.guarded_always A (M.sat f) (M.sat θ) s
  | fpUntil A f g =>
    intro s
    apply (M.equiv_iff ..).mpr
    change _ ↔ M.sat g s ∨ M.sat (conj f _) s
    rw [M.conj_eq]
    exact M.until_unfold A (M.sat f) (M.sat g) s
  | lfp A f g θ =>
    rw [M.imp_eq, Formula.everywhere, Formula.everywhere]
    intro s
    rw [PlayableModel.sat, PlayableModel.sat, M.imp_eq, M.imp_eq]
    have eq : M.sat (disj g (conj f (next A θ))) = M.step A (M.sat f) (M.sat g) (M.sat θ) := by
      funext t
      rw [PlayableModel.sat, M.conj_eq]
      rfl
    rw [eq]
    exact M.guarded_until A (M.sat f) (M.sat g) (M.sat θ) s
  | mp _ _ hf himp =>
    rw [M.imp_eq] at himp
    exact fun s => himp s (hf s)
  | nextMono A _ ih =>
    rw [M.imp_eq] at ih ⊢
    exact fun s => (M.laws s).mono ih
  | necessitate _ ih =>
    exact fun _ => ⟨fun _ => True, trivial, fun t _ => ⟨ih t, (M.laws t).safe _⟩⟩

def PlayableValid {Agent Atom : Type} (f : Formula Agent Atom) :=
  ∀ {S : Type} (M : PlayableModel Agent S Atom) (s : S), M.sat f s

theorem finiteValid_iff_playable {n atoms : Nat} (players : 0 < n) (p : Fin atoms)
    (f : Formula (Fin n) (Fin atoms)) : FiniteValid f ↔ PlayableValid f := by
  constructor
  · intro valid S M
    exact ((finiteValid_iff_derivable players p f).mp valid).sound_playable M
  · intro valid q G s
    rw [← G.toModel.induced_truth]
    exact valid _ _

def TrulyPlayableValid {Agent Atom : Type} (f : Formula Agent Atom) :=
  ∀ {S : Type} (M : PlayableModel Agent S Atom), (∀ s, (M.power s).TrulyPlayable) →
    ∀ s, M.sat f s

theorem finiteValid_iff_trulyPlayable {n atoms : Nat} (players : 0 < n) (p : Fin atoms)
    (f : Formula (Fin n) (Fin atoms)) : FiniteValid f ↔ TrulyPlayableValid f := by
  constructor
  · intro valid S M _ s
    exact (finiteValid_iff_playable players p f).mp valid M s
  · intro valid q G s
    rw [← G.toModel.induced_truth]
    exact valid G.toModel.inducedPowers G.toModel.trulyPlayable s

/-- A satisfying state in an abstract model yields some finite satisfying
table. There is no requirement to preserve that model's powers. -/
theorem finiteSat_iff_playable {n atoms : Nat} (players : 0 < n) (p : Fin atoms)
    (f : Formula (Fin n) (Fin atoms)) :
    (∃ (q : Nat) (G : FiniteCGS n q atoms) (s : Fin q), G.toModel.Satisfies f s) ↔
      ∃ (S : Type) (M : PlayableModel (Fin n) S (Fin atoms)) (s : S), M.sat f s := by
  constructor
  · rintro ⟨q, G, s, h⟩
    exact ⟨Fin q, G.toModel.inducedPowers, s, by rw [Model.induced_truth]; exact h⟩
  · rintro ⟨S, M, s, h⟩
    apply Classical.byContradiction
    intro no
    have valid : FiniteValid f.neg := fun {q} G t hit => no ⟨q, G, t, hit⟩
    exact (finiteValid_iff_playable players p f.neg).mp valid M s h

end ATL
