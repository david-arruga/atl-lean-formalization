import ATL.Model.RelationProbe

namespace ATL.RelationCheck
variable {q r p k : Nat}

variable {Agent S T Atom : Type}
variable (G : Model Agent S Atom) (H : Model Agent T Atom) (C : Agent → Prop)

def Describes (s : S) (m : G.CoalitionMove C s) (x : List S) :=
  ∀ u, u ∈ x ↔ G.moveOutcome C s m u

/-- Lists may repeat moves, repeat successors or reorder either.
Both coverage clauses are needed for quantified matching. -/
structure Faithful (s : S) (xs : Menu S) : Prop where
  sound : ∀ x ∈ xs, ∃ m, Describes G C s m x
  complete : ∀ m, ∃ x ∈ xs, Describes G C s m x

def family (C : Agent → Prop) (b : Bool) (D : Agent → Prop) := b = true ∧ D = C

theorem correct (s : S) (t : T) (xs : Menu S) (ys : Menu T)
    (a : Faithful G C s xs) (b : Faithful H C t ys)
    (R : S → T → Bool) (L : S → T → Prop) (h : ∀ u v, R u v = true ↔ L u v) :
    (matchesAt R xs ys).result = true ↔ Model.Refinement.test G H (· = C) L s t := by
  rw [matchesAt_eq]
  constructor
  · intro test D hd m
    change D = C at hd
    subst D
    obtain ⟨x,hx,cx⟩ := a.complete m
    obtain ⟨y,hy,g⟩ := test x hx
    obtain ⟨k,cy⟩ := b.sound y hy
    refine ⟨k,fun v hv => ?_⟩
    obtain ⟨u,hu,ok⟩ := g v ((cy v).mpr hv)
    exact ⟨u,(cx u).mp hu,(h u v).mp ok⟩
  · intro test x hx
    obtain ⟨m,cx⟩ := a.sound x hx
    obtain ⟨k,g⟩ := test C rfl m
    obtain ⟨y,hy,cy⟩ := b.complete k
    refine ⟨y,hy,fun v hv => ?_⟩
    obtain ⟨u,hu,ok⟩ := g v ((cy v).mp hv)
    exact ⟨u,(cx u).mpr hu,(h u v).mpr ok⟩

theorem optional (s : S) (t : T) (xs : Menu S) (ys : Menu T)
    (a : Faithful G C s xs) (b : Faithful H C t ys)
    (R : S → T → Bool) (L : S → T → Prop) (h : ∀ u v, R u v = true ↔ L u v)
    (back : Bool) :
    (if back then matchesAt R xs ys else (⟨true,0⟩ : Report)).result = true ↔
      Model.Refinement.test G H (family C back) L s t := by
  cases back
  · simp [Model.Refinement.test,family]
  · simpa only [Model.Refinement.test,family,true_and,if_true] using correct G H C s t xs ys a b R L h

end ATL.RelationCheck
