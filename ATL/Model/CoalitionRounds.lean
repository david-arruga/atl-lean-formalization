import ATL.Model.CoalitionRefinement

namespace ATL.Model.Refinement
variable {Agent Atom S T : Type}
variable (M : Model Agent S Atom) (N : Model Agent T Atom)
variable (F B : (Agent → Prop) → Prop)

theorem simulation (R : S → T → Prop) :
    Closed M N F (fun _ => False) R ↔ M.SimulationFor N F R :=
  ⟨fun h => ⟨h.agree,h.forth⟩,fun h => ⟨h.atoms,h.forth,fun _ e => e.elim⟩⟩

theorem bisimulation (R : S → T → Prop) :
    Closed M N F F R ↔ M.BisimulationFor N F R :=
  ⟨fun h => ⟨h.agree,h.forth,h.back⟩,fun h => ⟨h.atoms,h.forth,h.back⟩⟩

variable {q r : Nat} (G : Model Agent (Fin q) Atom) (H : Model Agent (Fin r) Atom)

theorem stopped : round G H F B (q*r) = round G H F B (q*r+1) := by
  simpa only [List.length_finRange] using stable G H F B
    (List.finRange q) (List.finRange r) List.mem_finRange List.mem_finRange

theorem finite (s t) :
    round G H F B (q*r) s t ↔ ∃ R, Closed G H F B R ∧ R s t :=
  ⟨fun h => ⟨_,closed G H F B _ (stopped F B G H),h⟩,
    fun ⟨_,c,h⟩ => survives G H F B c _ s t h⟩

theorem oneWay (s t) :
    round G H F (fun _ => False) (q*r) s t ↔ ∃ R, G.SimulationFor H F R ∧ R s t := by
  simp only [finite,simulation]

theorem twoWay (s t) :
    round G H F F (q*r) s t ↔ ∃ R, G.BisimulationFor H F R ∧ R s t := by
  simp only [finite,bisimulation]

theorem positive (s t) :
    round G H F (fun _ => False) (q*r) s t ↔ G.PositiveTheory H F s t :=
  (oneWay F G H s t).trans
    (G.positive_iff_simulated H F (Game.imageFinite_fin _) (Game.imageFinite_fin _) s t).symm

theorem agreement (s t) :
    round G H F F (q*r) s t ↔ G.AgreeOn H (Formula.SupportedBy F F) s t :=
  (twoWay F G H s t).trans
    (G.supported_iff_bisimilar H F (Game.imageFinite_fin _) (Game.imageFinite_fin _) s t).symm

theorem allCoalitions (s t) :
    round G H (fun _ => True) (fun _ => True) (q*r) s t ↔
      ∃ R, G.AlternatingBisimulation H R ∧ R s t := by
  simp only [twoWay,unrestricted_iff]

variable (P : IndexedATS Agent (Fin q) Atom) (Q : IndexedATS Agent (Fin r) Atom)

/-- One family contains only C. The other is empty or contains exactly C.
No complement closure is imposed on either family. -/
theorem specified (C : Agent → Prop) (back : Bool) (s t) :
    round P.toModel Q.toModel (· = C) (fun D => back = true ∧ D = C) (q*r) s t ↔
    ∃ R : Fin q → Fin r → Prop, R s t ∧
      (∀ ⦃u v⦄, R u v → ∀ p, P.label u p ↔ Q.label v p) ∧
      P.Matches Q R C ∧ (back = true → Q.Matches P (fun v u => R u v) C) := by
  rw [finite]
  constructor
  · rintro ⟨R,h,e⟩
    exact ⟨R,e,h.agree,(P.matches_iff Q R C).mpr (h.forth C rfl),
      fun b => (Q.matches_iff P _ C).mpr (h.back C ⟨b,rfl⟩)⟩
  · rintro ⟨R,e,a,f,b⟩
    refine ⟨R,⟨a,?_,?_⟩,e⟩
    · rintro _ rfl
      exact (P.matches_iff Q R _).mp f
    · rintro _ ⟨h,rfl⟩
      exact (Q.matches_iff P _ _).mp (b h)

end ATL.Model.Refinement
