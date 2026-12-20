import ATL.Encoding.ListedPickBudget

namespace ATL.Encoding.Listed.Wire.Pull.Selection
open Schedule

theorem single_row (k : Nat) (tag : Fin k → Log) :
    row (model (Path.singletonRow k) tag) = 2*k := by
  have e : (joint (d := (Path.singletonRow k).menus)) = fun _ => 2*k := by
    funext j
    have z (a : Fin k) : (j a).val = 0 := by
      have h : (j a).val < 1 := (j a).isLt
      omega
    have p : price 0 = 2 := rfl
    simp [joint,z,p,List.map_const',List.sum_replicate_nat,Nat.mul_comm]
  rw [row_eq,e]
  simp [List.map_const',fullProfiles_length,Path.one_entry]

theorem single_work (n : Nat) :
    source (Path.single n) (fun _ _ => []) = 2*(n+1) := by
  change row (model (Path.singletonRow (n+1)) (fun _ => [])) + 0 = _
  rw [single_row,Nat.add_zero]

theorem single_exact (m : Mode) (n : Nat) :
    allowance m (encode (Path.single n)) = 2*(n+1) := by
  have lb := covers m (Path.single n) (fun _ _ => [])
  rw [single_work] at lb
  apply Nat.le_antisymm _ lb
  have h : (Path.single n).menuEntries = n+1 := by
    change Listed.choices (Path.singletonRow (n+1)).menus + 0 = _
    simp [Listed.choices,Row.menus,Path.singletonRow,List.map_const',List.sum_replicate_nat]
  have e : once (prefixOf (Path.single n)) = n+1 := Nat.one_mul _
  rw [encoded_cost]
  simp only [h,e,(Path.single_cost n).1,Nat.sub_self,Nat.mul_zero,Nat.zero_add]
  omega

end ATL.Encoding.Listed.Wire.Pull.Selection
