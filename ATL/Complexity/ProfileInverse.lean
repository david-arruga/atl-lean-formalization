import ATL.Encoding.ProfileRank

/-! Division by suffix products inverts the canonical table order.
The zero-player case has one empty profile. -/
namespace ATL.Complexity.ProfileInverse
open Encoding ProfileRank

variable {k : Nat}
def unrank : {k : Nat} → (d : Menus k) → Fin (entries d) → Joint d
  | 0, _, _ => fun i => Fin.elim0 i
  | _+1, d, n =>
    let l := entries (tailMenus d)
    joinMove (d := d) ⟨n.val/l,by
      rw [Nat.div_lt_iff_lt_mul (entries_pos _),Nat.mul_comm]
      exact n.isLt⟩
      (unrank (tailMenus d) ⟨n.val%l,Nat.mod_lt _ (entries_pos _)⟩)

theorem index (d : Menus k) (n : Fin (entries d)) : rank d (unrank d n) = n.val := by
  induction k with
  | zero => have h : n.val < 1 := n.isLt; rw [rank]; omega
  | succ k ih =>
    rw [unrank,rank]
    let l := entries (tailMenus d)
    change n.val/l*l + rank (tailMenus d)
      (unrank (tailMenus d) ⟨n.val%l,Nat.mod_lt _ (entries_pos _)⟩) = _
    rw [ih,Nat.mul_comm]
    exact Nat.div_add_mod _ _

def code (d : Menus k) (j : Joint d) : Fin (entries d) := ⟨rank d j,below d j⟩

theorem digits (d : Menus k) (j : Joint d) : unrank d (code d j) = j :=
  injective d _ _ (index d _)

theorem inverse (d : Menus k) (n : Fin (entries d)) : code d (unrank d n) = n :=
  Fin.ext (index d n)

theorem row (d : Menus k) (n : Fin (entries d)) :
    (fullProfiles d)[n.val]? = some (unrank d n) := by
  have h := at_rank d (unrank d n)
  rwa [index] at h

end ATL.Complexity.ProfileInverse
