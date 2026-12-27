import ATL.Complexity.MarkerReach

/-! A relation transports exactly the real successors. Its extension to reachability uses closure of the discarded subgraph. -/
namespace ATL.Complexity.Marker
open HardLogic HardFragment Encoding
variable {S T : Type} {p q : Nat}

structure Link (G : Graph S p) (D : Graph T 1) (R : S → T → Prop) : Prop where
  live : ∀ s t, R s t → sat D t real
  labels : ∀ s t, R s t → ∀ i, G.label s i ↔ sat D t (ex (depth (i.val+1)))
  forth : ∀ s t, R s t → ∀ u, G.edge s u → ∃ v, D.edge t v ∧ R u v
  back : ∀ s t, R s t → ∀ v, D.edge t v → sat D v real → ∃ u, G.edge s u ∧ R u v
  closed : ∀ s t, R s t → ∀ u, Reach D t u → ¬ sat D u real → ∀ v, D.edge u v → ¬ sat D v real

variable {G : Graph S p} {D : Graph T 1} {R : S → T → Prop} (L : Link G D R) {s : S} {t : T}
include L

theorem forward (r : R s t) {u} (a : Reach G s u) : ∃ v, Reach D t v ∧ R u v := by
  induction a with
  | refl => exact ⟨_,.refl,r⟩
  | step _ e ih =>
    obtain ⟨v,b,d⟩ := ih
    obtain ⟨w,c,j⟩ := L.forth _ _ d _ e
    exact ⟨_,.step b c,j⟩

theorem back (r : R s t) {v} (a : Reach D t v) (h : sat D v real) : ∃ u, Reach G s u ∧ R u v := by
  induction a with
  | refl => exact ⟨_,.refl,r⟩
  | step b e ih =>
    obtain ⟨u,c,d⟩ := ih (Classical.byContradiction fun z => L.closed _ _ r _ b z _ e h)
    obtain ⟨w,g,j⟩ := L.back _ _ d _ e h
    exact ⟨_,.step c g,j⟩

theorem transfer (f : F p) (h : Small f) (r : R s t) : sat G s f ↔ sat D t (map f) := by
  induction f generalizing s t with
  | atom i => exact L.labels _ _ r i
  | neg g ih => exact not_congr (ih h r)
  | disj g j ih jh => exact or_congr (ih h.1 r) (jh h.2 r)
  | next q g ih =>
    cases q with
    | somePath => exact False.elim h
    | all =>
      rw [map,ax_iff]
      change sat G s (ax g) ↔ _
      simp only [ax_iff,guardReal,implies]
      constructor
      · intro a v e b
        obtain ⟨u,d,l⟩ := L.back _ _ r v e b
        exact (ih h l).mp (a u d)
      · intro a u e
        obtain ⟨v,d,l⟩ := L.forth _ _ r u e
        exact (ih h l).mpr (a v d (L.live _ _ l))
  | always q g ih =>
    cases q with
    | somePath => exact False.elim h
    | all =>
      change sat G s (ag g) ↔ _
      simp only [map,ag_iff,guardReal,implies]
      constructor
      · intro a v e b
        obtain ⟨u,d,l⟩ := back L r e b
        exact (ih h l).mp (a u d)
      · intro a u e
        obtain ⟨v,d,l⟩ := forward L r e
        exact (ih h l).mpr (a v d (L.live _ _ l))
  | «until» => exact False.elim h

end ATL.Complexity.Marker
