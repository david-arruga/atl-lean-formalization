import ATL.Encoding.ArrivalCommonMaterialization

/-! Derive the scanner clock from wire lengths and membership counts.
The prefix includes the first singleton when it exists. An unsuccessful
search checks one more boundary than a successful search. -/
namespace ATL.Encoding.Listed.Forward.Common.Scanner
variable {k p u : Nat}

theorem proposal_exact (xs : List (Fin u)) :
    proposalCost (indexWidth u) xs.length =
      2 * (proposal xs).length + 2 * xs.length + 1 := by
  rw [proposal,Wire.proposal_length,proposalCost,Nat.mul_add xs.length,
    Nat.mul_add xs.length,← Nat.mul_assoc,Nat.mul_comm xs.length 2,Nat.mul_assoc]
  omega

theorem body_exact (m : List (List (Fin u))) :
    bodyCost (indexWidth u) m = 2*(body m).length + 2*mass m + m.length + 1 := by
  induction m with
  | nil => simp [bodyCost,body,mass]
  | cons x m ih =>
    rw [show body (x::m) = proposal x ++ body m by rfl,List.length_append,bodyCost,
      List.map_cons,List.sum_cons,Nat.add_assoc,← bodyCost,proposal_exact,ih]
    simp only [mass,List.map_cons,List.sum_cons,List.length_cons]
    omega

theorem menu_exact (m : List (List (Fin u))) :
    menuCost (indexWidth u) m = 2*(menu m).length + 2*mass m + 1 := by
  rw [menuCost,body_exact,menu_length]; omega

variable (r : Row k p u)

def visited : List (Fin k) → List (Fin k)
  | [] => []
  | i::is => i :: if (r.moves i).length = 1 then [] else visited is

def miss (is : List (Fin k)) :=
  if is.find? (fun i => (r.moves i).length == 1) = none then 1 else 0

def volume (is : List (Fin k)) := (is.map fun i => mass (r.moves i)).sum

theorem seek_exact (is : List (Fin k)) :
    seekCost r is = 3*(menus r (visited r is)).length + 2*volume r (visited r is) +
      2*(visited r is).length + miss r is := by
  induction is with
  | nil => simp [seekCost,menus,visited,volume,miss]
  | cons i is ih =>
    rw [seekCost,menu_exact]
    by_cases h : (r.moves i).length = 1
    · simp [visited,miss,h,menus,volume,List.find?]
      omega
    · simp only [visited,if_neg h,miss,List.find?_cons,show ((r.moves i).length == 1) = false by simp [h],
        menus,List.flatMap_cons,List.length_append,List.length_cons,
        volume,List.map_cons,List.sum_cons] at ih ⊢
      omega

theorem slots_exact (is : List (Fin k)) :
    slotCost r is = 2*(menus r is).length + 2*volume r is + 2*is.length + 1 := by
  induction is with
  | nil => simp [slotCost,menus,volume]
  | cons i is ih =>
    rw [slotCost,List.map_cons,List.sum_cons,Nat.add_assoc _ _ 1,← slotCost,menu_exact,ih]
    simp only [menus,List.flatMap_cons,List.length_append,List.length_cons,
      volume,List.map_cons,List.sum_cons]
    omega

def inspected := visited r (List.finRange k)
def prefixBits := p + (menus r (inspected r)).length

theorem search_exact :
    searchTime r = 3*prefixBits r + 2*volume r (inspected r) +
      2*(inspected r).length + 4 + miss r (List.finRange k) := by
  rw [searchTime,seek_exact,returnCost,labelCost,prefixBits,inspected]
  omega

theorem slots_full :
    slotTime r = 2*(ordinary r).length + 2*r.weight + 2*k + 4 := by
  rw [slotTime,slots_exact,ordinary,List.length_append,Vector.length_toList,
    List.length_finRange,labelCost,volume,Row.weight]
  omega

end ATL.Encoding.Listed.Forward.Common.Scanner
