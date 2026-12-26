import ATL.Encoding.GuardedActiveRow

/-! REP-005(1). Uniform linear cost in a coordinate-priced table
without supplied keys. For a price of one per full entry the tree
size is uniformly quasi-linear. The time bound also pays for reading
each of the indexed local menu counts. -/
namespace ATL.Encoding.Guarded.Active
variable {k p q : Nat}

def build (ds : Fin q → Packed.Data k p q) := batch fun s => convert (ds s) s

theorem slot (ds : Fin q → Packed.Data k p q) (i : Fin q) :
    (build ds).out[i.val]? = some (convert (ds i) i).out := batch_get _ _

theorem missing (ds : Fin q → Packed.Data k p q) (i : Fin q) :
    (build ds).out[i.val]? = some none ↔ entries (ds i).menus ≠ (ds i).dest.length := by
  rw [slot,Option.some.injEq,reject]

variable (r : Fin q → GameRow k p q)

def mass := q + sum fun i => entries (r i).menus

def out := fun i => row (r i) i

def implicit := q + sum fun i => Compression.formulaSize (out r i).program

theorem same_rows :
    (build (Packed.packed r)).out = (List.finRange q).map (fun i => some (out r i)) := by
  rw [build,batch_out]
  exact List.map_congr_left fun i _ => read (r i) i

theorem counted (i : Fin q) : count (r i).menus ≤ (mass r).log2 := by
  have a : entries (r i).menus ≤ mass r :=
    Nat.le_trans (local_le (fun j => entries (r j).menus) i) (Nat.le_add_left ..)
  exact (Nat.le_log2 (Nat.ne_of_gt (Nat.lt_of_lt_of_le (entries_pos _) a))).mpr
    (Nat.le_trans (doubling _) a)

/-- The time estimate holds with any common upper bound on the
number of non-singleton players in a row. -/
theorem time_for (b : Nat) (h : ∀ i, count (r i).menus ≤ b) :
    (build (Packed.packed r)).cost ≤ 9*k*q+(6*b+33)*mass r+2 := by
  have u := sum_affine (fun i => (convert (Packed.pack (r i)) i).cost)
    (fun i => entries (r i).menus) (6*b+33) (9*k+10) (by
      intro i
      have l := Nat.mul_le_mul_right (entries (r i).menus)
        (show 6*count (r i).menus+33 ≤ 6*b+33 by have := h i; omega)
      have t := cost (Packed.pack (r i)) i
      change _ ≤ 9*k+(6*count (r i).menus+33)*entries (r i).menus+10 at t
      omega)
  rw [build,batch_cost,mass]
  unfold Packed.packed
  simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc] at u ⊢
  omega

theorem indexed :
    (build (Packed.packed r)).cost ≤ 9*k*q+(6*(mass r).log2+33)*mass r+2 :=
  time_for r _ (counted r)

theorem coordinates :
    (build (Packed.packed r)).cost ≤ 33*((k+1)*mass r+1) := by
  have z := time_for r k (fun i => players _)
  have h := Nat.mul_le_mul_left k (show q ≤ mass r from Nat.le_add_right ..)
  simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc,Nat.one_mul] at z ⊢
  omega

theorem trees : implicit r ≤ 2*(mass r*((mass r).log2+1)) := by
  have u := sum_affine (fun i => Compression.formulaSize (out r i).program)
    (fun i => entries (r i).menus) (2*(mass r).log2+1) 1 (by
      intro i
      rw [out,length]
      exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (by have := counted r i; omega)) _)
  let a := (mass r).log2
  rw [Nat.mul_comm (mass r)]
  change implicit r ≤ 2*((a+1)*mass r)
  change _ ≤ (2*a+1)*_ + 1*q at u
  unfold implicit mass
  simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc,Nat.one_mul] at u ⊢
  omega

theorem whole (hk : 0 < k) :
    (build (Packed.packed r)).cost ≤ 9*k*q+(6*(mass r).log2+33)*mass r+2 ∧
    (build (Packed.packed r)).cost ≤ 33*((k+1)*mass r+1) ∧
    implicit r ≤ 2*(mass r*((mass r).log2+1)) ∧
    (build (Packed.packed r)).out = (List.finRange q).map (fun i => some (out r i)) ∧
    (game hk r).toModel.AlternatingBisimulation
      (game hk fun i => (out r i).expand).toModel Eq :=
  ⟨indexed r,coordinates r,trees r,same_rows r,same hk fun i => (faithful (r i) i).symm⟩

end ATL.Encoding.Guarded.Active
