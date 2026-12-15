import ATL.Complexity.MenuOrdinal
import ATL.Encoding.ProfileRank

/-! The unmarked counter is exactly the existing menu block.
The index of a marked configuration selects a canonical profile. -/
namespace ATL.Complexity.MenuLayout
open Encoding Block TapeView WidthControl WidthPass WidthReturn CountControl MenuSweep MenuOrdinal

variable {k : Nat}

def fresh : {k : Nat} → Menus k → Digits
  | 0, _ => []
  | _+1,d => fresh (tailMenus d) ++ [(0,(d 0).val-1)]

theorem snoc (ds : Digits) (a : Nat) :
    reset (ds ++ [(0,a)]) = reset ds ++ [(0,a)] ∧
    total (ds ++ [(0,a)]) = total ds * (a+1) ∧
    marks (ds ++ [(0,a)]) = marks ds ++ MenuCarry.digit 0 a := by
  induction ds with
  | nil => simp [reset,total,marks]
  | cons d ds ih =>
    obtain ⟨i,j⟩ := d
    simp [reset,total,marks,ih.1,ih.2.1,ih.2.2,Nat.mul_right_comm]

theorem layout (d : Menus k) :
    reset (fresh d) = fresh d ∧ total (fresh d) = entries d ∧
    marks (fresh d) = (raw 3 ((positive.seq k).bits d)).reverse := by
  induction k with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ k ih =>
    obtain ⟨h,t,m⟩ := ih (tailMenus d)
    obtain ⟨x,y,z⟩ := snoc (fresh (tailMenus d)) ((d 0).val-1)
    have pos := (d 0).property
    have e : (d 0).val-1+1 = (d 0).val := by omega
    rw [fresh,x,y,z,h,t,m,e,entries]
    change _ ∧ _ ∧ _ = (raw 3 (positive.bits (d 0) ++
      (positive.seq k).bits (tailMenus d))).reverse
    simp [MenuCarry.digit,used,e,positive,WidthEntry.header,raw,units,plain,zero]

def Ready (d : Menus k) (ds : Digits) := reset ds = fresh d

theorem bound {d : Menus k} {ds : Digits} (h : Ready d ds) :
    total ds = entries d ∧ value ds < entries d ∧
    (marks ds).length = ((positive.seq k).bits d).length := by
  have t := (reset_spec ds).2.1
  have m := (reset_spec ds).2.2.2
  rw [show reset ds = fresh d from h,(layout d).2.1] at t
  rw [show reset ds = fresh d from h,(layout d).2.2, List.length_reverse,raw,List.length_map] at m
  exact ⟨t.symm,t.symm ▸ below ds,m.symm⟩

theorem profile {d : Menus k} {ds : Digits} (h : Ready d ds) :
    ∃ j : Joint d, ProfileRank.rank d j = value ds ∧
      (fullProfiles d)[value ds]? = some j := by
  have lt : value ds < (fullProfiles d).length := by rw [fullProfiles_length]; exact (bound h).2.1
  let j := (fullProfiles d)[value ds]
  have lt' : ProfileRank.rank d j < (fullProfiles d).length := by
    rw [fullProfiles_length]; exact ProfileRank.below d j
  have a := ProfileRank.at_rank d j
  rw [List.getElem?_eq_getElem lt',Option.some.injEq] at a
  refine ⟨j,?_,List.getElem?_eq_getElem lt⟩
  have ne := List.pairwise_iff_getElem.mp (fullProfiles_nodup d)
  by_cases e : ProfileRank.rank d j = value ds
  · exact e
  rcases Nat.lt_or_gt_of_ne e with l | l
  · exact False.elim (ne _ _ lt' lt l a)
  · exact False.elim (ne _ _ lt lt' l a.symm)

end ATL.Complexity.MenuLayout
