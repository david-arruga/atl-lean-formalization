import ATL.Satisfiability.HintikkaResponsive

/-! Correctness of the prepared-input variant. The input to SR has
changed. This does not establish GS09 Theorem 5.15 for the original
formula, as the separating example at the end shows. -/
namespace ATL.Hintikka.Tableau.Prepare
open Form Board
variable {n : Nat} {P S : Type} {p : P} {f : F n P}
  (O : Orders (input p f) p) {l : List (Event n P)}

theorem responsive (M : Model (Fin n) S P) : O.Responsive M := by
  intro s _ x h e d b
  exact (target_decided s.property e d).resolve_right (fun k => k M x h b)

theorem survives (l : List (Event n P)) (M : Model (Fin n) S P) (x : S)
    (win : extended M x f) : O.IsOpen l :=
  O.responsive_open M (responsive O M) l x ((equivalent M x p f).mpr win)

variable {O}
theorem small (a : O.Agenda l) (d : O.IsOpen l) :
    ∃ (T : Type) (M : Model (Fin n) T P) (s : T) (xs : List T),
      xs.length ≤ capacity (input p f) * (11 * size (input p f) + 10) ∧ (∀ x, x ∈ xs) ∧
      (∀ z i, ∃ k : Nat, 0 < k ∧ k ≤ 2 * (11 * size (input p f) + 9) ∧ M.Action z i = Fin k) ∧
      M.Satisfies (core f) s ∧ M.SatisfiesPositional (core f) s := by
  obtain ⟨T,M,s,xs,b,m,c,t⟩ := Orders.finite_model a d
  have fin : M.ImageFinite := fun _ => ⟨xs,fun _ => m _⟩
  rw [M.satisfiesPositional_eq_of_imageFinite fin] at t
  have u := (equivalent M s p f).mp t
  exact ⟨T,M,s,xs,b,m,c,u,by rw [M.satisfiesPositional_eq_of_imageFinite fin]; exact u⟩

theorem correct (a : O.Agenda l) :
    O.IsOpen l ↔ ∃ (T : Type) (M : Model (Fin n) T P) (s : T), M.Satisfies (core f) s := by
  constructor
  · intro d
    obtain ⟨T,M,s,_,_,_,_,h,_⟩ := small a d
    exact ⟨T,M,s,h⟩
  · rintro ⟨T,M,s,h⟩
    exact survives O l M s h

theorem project {g : Formula (Fin n) P} {R : Orders (input p (source g)) p}
    (a : R.Agenda l) :
    R.IsOpen l ↔ ∃ (T : Type) (M : Model (Fin n) T P) (s : T), M.Satisfies g s := by
  rw [correct a]
  simp only [roundtrip]

theorem separation (q : Bool) (R : Orders Minimality.seed q)
    (T : Orders (input q Minimality.seed) q) {jobs : List (Event 1 Bool)}
    (agenda : R.Agenda jobs) (tests : List (Event 1 Bool)) :
    ¬ R.IsOpen jobs ∧ T.IsOpen tests :=
  ⟨Orders.literal_closed R agenda,survives T tests Minimality.one () (Minimality.satisfies ())⟩

end ATL.Hintikka.Tableau.Prepare
