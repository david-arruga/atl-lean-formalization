import ATL.Complexity.ImplicitBoolean

/-! A single ordered test and its fallback suffice. Both locations
have the same transition program. Only state one is labelled. -/
namespace ATL.Complexity.Implicit.Boolean
open Encoding Guarded
variable {k : Nat} (c : Assignment k) (f : Formula k)

def row (t : Fin 2) : Guarded.Row k 1 2 :=
  ⟨#v[t == 1],binary k,⟨[(guard f,1)],0⟩⟩

def target (t : Fin 2) := t == 1

theorem output (t : Fin 2) (x y : Assignment k) :
    target ((row f t).program.run (merge c (set x) (set y))) =
      satisfy f (fun i => if c i then x i else y i) := by
  rw [merge_eq]
  change target (if (guard f).eval (fun i => (if c i then x i else y i).toNat) then 1 else 0) = _
  rw [realizes]
  split <;> simp_all [target]

theorem reduce (t : Fin 2) : wins (row f t) c target ↔ truth c f := by
  constructor
  · rintro ⟨j,h⟩
    refine ⟨get j,fun y => ?_⟩
    erw [← output c f t,onto j]
    exact h _
  · rintro ⟨x,h⟩
    refine ⟨set x,fun j => ?_⟩
    have e := h (get j)
    erw [← output c f t,onto j] at e
    exact e

def game (h : 0 < k) : Guarded.Input :=
  ⟨⟨k,h⟩,⟨1,by decide⟩,⟨2,by decide⟩,0,row f⟩

theorem oneStep (h : 0 < k) :
    (game f h).model.cpre (fun a => c a = true) (fun t => target t = true) (0 : Fin 2) ↔
      truth c f :=
  (predecessor (game f h) (0 : Fin 2) c target).symm.trans (reduce c f 0)

theorem next (h : 0 < k) :
    (game f h).model.Satisfies (.next (fun a => c a = true) (.atom (0 : Fin 1))) (0 : Fin 2) ↔ truth c f := by
  erw [Model.satisfies_next_iff_cpre]
  exact oneStep c f h

theorem small (h : 0 < k) : (game f h).units ≤ 7*k+4*f.nodes+9 := by
  have a : Listed.choices (binary k) ≤ 2*k :=
    sum_constant (fun i => ((binary k) i).val) 2 (fun _ => Nat.le_refl _)
  have l := linear f
  have b := sum_constant (fun t => ToExplicit.mass (row f t)) (3*k+2*f.nodes+3) (by
    intro i
    simp only [ToExplicit.mass,row,Program.size,weight]
    omega)
  change k+1+2+sum (fun t => ToExplicit.mass (row f t)) ≤ _
  omega

end ATL.Complexity.Implicit.Boolean
