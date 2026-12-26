import ATL.Encoding.GuardedSeparation
import ATL.Encoding.GuardedSparseSize

/-! REP-005(1). Changing the legal natural numbers of a target
menu cannot circumvent the unit-entry obstruction. The reduction
changes no states and at most doubles the size of the tests at the
single related target location. -/
namespace ATL.Encoding.Guarded.Cube
open Compression

private theorem reverse {A P S T : Type} {M : Model A S P} {N : Model A T P}
    {R : S → T → Prop} (h : M.AlternatingBisimulation N R) :
    N.AlternatingBisimulation M (fun t s => R s t) :=
  ⟨fun _ _ e p => (h.atoms e p).symm,h.back,h.forth⟩

/-- Arbitrary order, holes in the menus, and tests for illegal
values are permitted. Neither the number of locations nor the
size of the menus on the target side is bounded. -/
theorem no_sparse_linear (c threshold : Nat) :
    ∃ (k : Nat) (hk : 0 < k) (q : Nat) (r : Fin q → GameRow k k q) (s : Fin q),
      let m := q + sum (fun i => entries (r i).menus)
      threshold ≤ m ∧
      ∀ (t : Nat) (rs : Fin t → Sparse.Named k k t) (z : Fin t) (R : Fin q → Fin t → Prop),
        (game hk r).toModel.AlternatingBisimulation (Sparse.model rs) R →
        R s z → c * m < formulaSize (rs z).program := by
  obtain ⟨k,hk,q,r,s,lo,h⟩ := no_uniform_linear (2*c) threshold
  refine ⟨k,hk,q,r,s,lo,?_⟩
  intro t rs z R b rel
  have nr := reverse (Sparse.identity hk rs)
  have eq : (fun a b : Fin t => b = a) = Eq := funext fun _ => funext fun _ => propext eq_comm
  rw [eq] at nr
  have e := reverse (through_eq nr (reverse b))
  have a := h t (fun i => Sparse.numbered (rs i)) z R e rel
  have u := Nat.lt_of_lt_of_le a (Sparse.formula_bound (rs z))
  rw [Nat.mul_assoc 2] at u
  omega

end ATL.Encoding.Guarded.Cube
