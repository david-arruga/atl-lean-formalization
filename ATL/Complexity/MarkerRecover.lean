import ATL.Complexity.MarkerTransfer

/-! Keep the same finite carrier and put self loops on unused vertices. Read each atom in the original target graph before restricting edges. -/
namespace ATL.Complexity.Marker
open HardLogic HardFragment Encoding
variable {S T : Type} {p q : Nat}

variable (D : Graph T 1) (t : T)

def active (u : T) := Reach D t u ∧ sat D u real

theorem stability (a : sat D t (ag stable)) (u : T) (h : Reach D t u) :
    (sat D u real → ∃ v, D.edge u v ∧ sat D v real) ∧
    (¬sat D u real → ∀ v, D.edge u v → ¬sat D v real) := by
  simpa only [stable,guardReal,conj,implies,neg,ax_iff,ex_iff] using (ag_iff ..).mp a u h

def restrict (p : Nat) (a : sat D t (ag stable)) : Graph T p where
  edge u v := (active D t u ∧ D.edge u v ∧ sat D v real) ∨ (¬ active D t u ∧ v = u)
  label u i := sat D u (ex (depth (i.val+1)))
  serial u := by
    by_cases h : active D t u
    · obtain ⟨v,e,b⟩ := (stability D t a u h.1).1 h.2
      exact ⟨v,.inl ⟨h,e,b⟩⟩
    · exact ⟨u,.inr ⟨h,rfl⟩⟩

theorem recover (p : Nat) (a : sat D t (ag stable)) :
    Link (restrict D t p a) D (fun u v => active D t u ∧ u = v) := by
  constructor
  · rintro u _ ⟨h,rfl⟩; exact h.2
  · rintro u _ ⟨h,rfl⟩ i; exact Iff.rfl
  · rintro u _ ⟨h,rfl⟩ v (⟨_,e,g⟩|⟨b,_⟩)
    · exact ⟨_,e,⟨.step h.1 e,g⟩,rfl⟩
    · exact (b h).elim
  · rintro u _ ⟨h,rfl⟩ v e g
    exact ⟨_,.inl ⟨h,e,g⟩,⟨.step h.1 e,g⟩,rfl⟩
  · rintro u _ ⟨h,rfl⟩ v b
    exact (stability D t a v (h.1.trans b)).2

theorem reflect {f : F p} (h : Small f) (a : CTL.FiniteSatisfiable (reduce f)) :
    CTL.FiniteSatisfiable f := by
  obtain ⟨q,e,l,s,u,b⟩ := a
  let G : Graph (Fin q) 1 := ⟨e,l,s⟩
  change sat G u (reduce f) at b
  rw [reduce,conj,conj] at b
  let H := restrict G u p b.2.1
  exact ⟨q,H.edge,H.label,H.serial,u,
    (transfer (recover G u p b.2.1) f h (s:=u) (t:=u) ⟨⟨.refl,b.1⟩,rfl⟩).mpr b.2.2⟩

end ATL.Complexity.Marker
