import ATL.Encoding.RelationChoice

namespace ATL.Encoding.Listed.Relation.ChoiceGraph
open Vertex
variable {S : Type} {A : S → Type} (G : Arena S A)
variable (back : Bool)

theorem lift {P : S → Prop} (h : closed G P) : valid G back (Lift G P) := by
  intro x y g
  cases g with
  | same v =>
    exact ⟨rfl,fun u e => ⟨u,e,.same _⟩,fun _ u e => ⟨u,e,.same _⟩⟩
  | base s hs =>
    obtain ⟨e,a⟩ := h s hs
    refine ⟨by simp [label,e],?_⟩
    cases t : G.all s with
    | true =>
      rw [if_pos t] at a
      constructor
      · intro u hu
        rw [edge,if_pos t] at hu
        obtain ⟨i,rfl⟩ := hu
        exact ⟨pin s i true,by rw [edge,if_pos t]; exact ⟨_,rfl⟩,.pin s i (a i)⟩
      · intro _ u hu
        rw [edge,if_pos t] at hu
        obtain ⟨i,rfl⟩ := hu
        exact ⟨pin s i false,by rw [edge,if_pos t]; exact ⟨_,rfl⟩,.pin s i (a i)⟩
    | false =>
      simp only [t,Bool.false_eq_true,if_false] at a
      obtain ⟨i,hi⟩ := a
      constructor
      · intro u hu
        simp only [edge,t,Bool.false_eq_true,if_false] at hu
        rcases hu with ⟨_,rfl⟩ | ⟨j,rfl⟩
        · exact ⟨ask s (some i),by simp [edge,t],.ask s i hi⟩
        · exact ⟨ask s (some j),by simp [edge,t],.same _⟩
      · intro _ u hu
        simp [edge,t] at hu
        obtain ⟨j,rfl⟩ := hu
        exact ⟨ask s (some j),by simp [edge,t],.same _⟩
  | ask s i hi =>
    have a (j : A s) : Lift G P (pin s j false) (pin s j (G.mark s i j)) := by
      cases e : G.mark s i j with
      | false => exact .same _
      | true =>
        obtain rfl := (G.exactMark ..).mp e
        exact .pin _ _ hi
    refine ⟨rfl,?_,?_⟩
    · rintro u ⟨j,rfl⟩
      exact ⟨_,⟨j,rfl⟩,a j⟩
    · rintro _ u ⟨j,rfl⟩
      exact ⟨_,⟨j,rfl⟩,a j⟩
  | pin s i hi =>
    refine ⟨rfl,?_,?_⟩
    · rintro _ rfl
      exact ⟨_,rfl,.base _ hi⟩
    · rintro _ _ rfl
      exact ⟨_,rfl,.base _ hi⟩

theorem forcePin {R : Rel A} (ok : valid G back R) (s : S) (i j : A s) (b : Bool)
    (h : R (pin s i false) (pin s j b)) : i = j ∧
      R (base (G.step s i) false) (base (G.step s j) b) := by
  obtain ⟨a,g,_⟩ := ok _ _ h
  have e : i = j := by simpa [label] using a
  obtain ⟨v,hv,f⟩ := g (base (G.step s i) false) rfl
  rw [edge] at hv
  exact ⟨e,hv ▸ f⟩

theorem project {R : Rel A} (ok : valid G back R) :
    closed G (fun s => R (base s false) (base s true)) := by
  intro s h
  obtain ⟨a,g,_⟩ := ok _ _ h
  refine ⟨by simpa [label] using a.symm,?_⟩
  cases t : G.all s with
  | true =>
    rw [if_pos rfl]
    intro i
    obtain ⟨v,hv,f⟩ := g (pin s i false) (by rw [edge,if_pos t]; exact ⟨_,rfl⟩)
    rw [edge,if_pos t] at hv
    obtain ⟨j,rfl⟩ := hv
    obtain ⟨rfl,k⟩ := forcePin G back ok s i j _ f
    exact k
  | false =>
    rw [if_neg (by decide)]
    obtain ⟨v,hv,f⟩ := g (ask s none) (by simp [edge,t])
    simp [edge,t] at hv
    obtain ⟨i,rfl⟩ := hv
    obtain ⟨u,⟨j,rfl⟩,k⟩ := (ok _ _ f).2.1 (pin s i false) ⟨i,rfl⟩
    obtain ⟨rfl,d⟩ := forcePin G back ok s i j _ k
    simp only [flag,(G.exactMark s i i).mpr rfl] at d
    exact ⟨i,d⟩

theorem reflects (s : S) : related G back s ↔ safe G s := by
  constructor
  · rintro ⟨R,h,g⟩
    exact ⟨_,project G back h,g⟩
  · rintro ⟨P,h,g⟩
    exact ⟨_,lift G back h,.base s g⟩

end ATL.Encoding.Listed.Relation.ChoiceGraph
