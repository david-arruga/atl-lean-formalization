import ATL.Complexity.MarkerSyntax

/-! On serial graphs the path clause for AG agrees with finite reachability, including the initial vertex. -/
namespace ATL.Complexity.Marker
open HardLogic HardFragment Encoding
variable {S T : Type} {p q : Nat}

inductive Reach (G : Graph S p) (s : S) : S → Prop
  | refl : Reach G s s
  | step {t u} : Reach G s t → G.edge t u → Reach G s u

variable {G : Graph S p} {s t u : S}

theorem Reach.trans (a : Reach G s t) (b : Reach G t u) : Reach G s u := by
  induction b with
  | refl => exact a
  | step _ e ih => exact .step ih e

theorem agStep {f : F p} (h : sat G s (ag f)) (e : G.edge s t) : sat G t (ag f) := by
  intro v a i
  let w : Nat → S := fun n : Nat => Nat.casesOn n s v
  have d : CTL.PathFrom G.edge s w := by
    refine ⟨rfl,?_⟩
    rintro (_|j)
    · exact (show G.edge s (v 0) by rw [a.1]; exact e)
    · exact a.2 j
  exact h w d (i+1)

theorem ag_iff (G : Graph S p) (s : S) (f : F p) :
    sat G s (ag f) ↔ ∀ t, Reach G s t → sat G t f := by
  constructor
  · intro h t a
    have d : sat G t (ag f) := by
      induction a with
      | refl => exact h
      | step _ e ih => exact agStep ih e
    obtain ⟨_,e⟩ := G.serial t
    obtain ⟨v,b,_⟩ := path G t e
    have r := d v b 0
    rw [b.1] at r
    exact r
  · intro h v a i
    apply h
    induction i with
    | zero => rw [a.1]; exact .refl
    | succ i ih => exact .step ih (a.2 i)

end ATL.Complexity.Marker
