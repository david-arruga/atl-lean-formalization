import ATL.Encoding.GuardedPacked

/-! REP-005(1). Checked rows of a complete destination table. A row
slot is absent exactly when its list length is wrong. The result is a
materialized list in location order. Correctness refers to that list. -/
namespace ATL.Encoding.Guarded.Packed
variable {k p q : Nat}

def build (ds : Fin q → Data k p q) :=
  batch fun i => convert (ds i) i

theorem length (ds : Fin q → Data k p q) :
    (build ds).out.length = q := by
  rw [build,batch_out,List.length_map,List.length_finRange]

theorem slot (ds : Fin q → Data k p q) (i : Fin q) :
    (build ds).out[i.val]? = some (convert (ds i) i).out :=
  batch_get _ _

theorem missing (ds : Fin q → Data k p q) (i : Fin q) :
    (build ds).out[i.val]? = some none ↔ entries (ds i).menus ≠ (ds i).dest.length := by
  rw [slot,Option.some.injEq,no_truncation]

def bare (ds : Fin q → Data k p q) := q + 1 + sum (fun i => entries (ds i).menus)

theorem build_cost (ds : Fin q → Data k p q) :
    (build ds).cost ≤ (unitPrice k + 4) * bare ds := by
  have t := sum_affine (fun i => (convert (ds i) i).cost) (fun i => entries (ds i).menus)
    (unitPrice k) (unitPrice k) (by intro i; rw [← Nat.mul_succ]; exact cost _ _)
  rw [build,batch_cost,bare,Nat.add_mul,Nat.mul_add,Nat.mul_succ]
  omega

variable (r : Fin q → GameRow k p q)

def packed := fun i => pack (r i)

theorem exact_rows :
    (build (packed r)).out.map (Option.map Row.expand) =
      (List.finRange q).map (fun i => some (r i)) := by
  rw [build,batch_out,List.map_map]
  apply List.map_congr_left
  intro i _
  exact faithful (r i) i

/-- Each row in the witness game is read from the corresponding
successful slot. Equality of states includes the source start. -/
theorem whole (hk : 0 < k) :
    (build (packed r)).cost ≤ (unitPrice k + 4) *
      (q + 1 + sum (fun i => entries (r i).menus)) ∧
    ∃ ys : Fin q → Row k p q,
      (∀ i : Fin q, (build (packed r)).out[i.val]? = some (some (ys i))) ∧
      (game hk r).toModel.AlternatingBisimulation
        (game hk (fun i => (ys i).expand)).toModel Eq := by
  refine ⟨build_cost _,fun i => FromExplicit.row (r i) i,?_,?_⟩
  · intro i
    rw [slot]
    exact congrArg some (recover (r i) i)
  · exact same hk (fun i => (FromExplicit.expand (r i) i).symm)

theorem monotone {K : Nat} (h : k ≤ K) : unitPrice k ≤ unitPrice K := by
  unfold unitPrice
  exact Nat.add_le_add_right (Nat.mul_le_mul (by omega) (by omega)) _

theorem fixed {K : Nat} (h : k ≤ K) :
    (build (packed r)).cost ≤ (unitPrice K + 4) *
      (q + 1 + sum (fun i => entries (r i).menus)) :=
  Nat.le_trans (build_cost _) (Nat.mul_le_mul_right _ (Nat.add_le_add_right (monotone h) _))

end ATL.Encoding.Guarded.Packed
