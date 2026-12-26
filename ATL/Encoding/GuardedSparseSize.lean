import ATL.Encoding.GuardedSparseGame

/-! Compare the guard trees before and after the names are replaced
by positions. An equality becomes a single equality or the two-node
false test. These estimates count no menu traversal costs. -/
namespace ATL.Encoding.Guarded.Sparse
open Compression
variable {k p q : Nat} (r : Named k p q)

private theorem tests_bound (xs : Rules k q) :
    ((rewriteRules (substitute r) xs).out.map fun z => z.1.size).sum ≤
      2*(xs.map fun z => z.1.size).sum := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons z xs ih =>
    obtain ⟨g,_⟩ := z
    simp only [rewriteRules,List.map_cons,List.sum_cons,Nat.mul_add]
    exact Nat.add_le_add (rewrite_size r g) ih

theorem formula_bound : formulaSize (numbered r).program ≤ 2*formulaSize r.program := by
  have := tests_bound r r.program.rules
  simp only [numbered,rewriteProgram,formulaSize]
  omega

theorem printed_bound (x : Source) : Boundary.implicitSize (number x).out ≤ 2*printed x := by
  have h := sum_affine (fun i : Fin x.states.val => formulaSize ((number x).out.rows i).program)
    (fun i => formulaSize (x.rows i).program) 2 0 (by
      intro i
      rw [at_state,Nat.add_zero]
      exact formula_bound (x.rows i))
  change x.states.val+sum (fun i : Fin x.states.val => formulaSize ((number x).out.rows i).program)
    ≤ 2*printed x
  unfold printed
  omega

end ATL.Encoding.Guarded.Sparse
