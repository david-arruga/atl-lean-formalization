import ATL.Complexity.MarkerDepth

/-! Transport serial models to the required finite interval without a new satisfiability assumption. -/
namespace ATL.Complexity.Marker
open HardLogic HardFragment Encoding
variable {S T : Type} {p q : Nat}

variable {G : Graph S p} {D : Graph T p}

theorem Reach.send (f : S → T) (h : ∀ s t, G.edge s t → D.edge (f s) (f t))
    {s t : S} (a : Reach G s t) : Reach D (f s) (f t) := by
  induction a with
  | refl => exact .refl
  | step _ e ih => exact .step ih (h _ _ e)

def number (c : Numbering S q) (G : Graph S p) : Graph (Fin q) p where
  edge i j := G.edge (c.decode i) (c.decode j)
  label i := G.label (c.decode i)
  serial i := by
    obtain ⟨s,a⟩ := G.serial (c.decode i)
    exact ⟨c.encode s,by simpa using a⟩

theorem number_iff (c : Numbering S q) (s : S) (f : F p) (h : Small f) :
    sat (number c G) (c.encode s) f ↔ sat G s f := by
  have e (i j) (a : G.edge i j) : (number c G).edge (c.encode i) (c.encode j) := by
    simpa [number] using a
  induction f generalizing s with
  | atom a => simp [number]
  | neg g ih => exact not_congr (ih s h)
  | disj g j ih jh => exact or_congr (ih s h.1) (jh s h.2)
  | next q g ih =>
    cases q with
    | somePath => exact False.elim h
    | all =>
      rw [show CTL.Formula.next .all g = ax g from rfl,ax_iff,ax_iff]
      refine ⟨fun a t b => (ih t h).mp (a _ (e _ _ b)),fun a i b => ?_⟩
      have u := (ih (c.decode i) h).mpr (a _ (by simpa [number] using b))
      simpa using u
  | always q g ih =>
    cases q with
    | somePath => exact False.elim h
    | all =>
      rw [show CTL.Formula.always .all g = ag g from rfl,ag_iff,ag_iff]
      refine ⟨fun a t b => (ih t h).mp (a _ (b.send _ e)),fun a i b => ?_⟩
      have v : Reach G s (c.decode i) := by
        simpa using (b.send (D:=G) c.decode (fun _ _ l => l))
      simpa using (ih _ h).mpr (a _ v)
  | «until» => exact False.elim h

end ATL.Complexity.Marker
