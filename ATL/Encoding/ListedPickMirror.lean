import ATL.Encoding.ListedPickWalk

namespace ATL.Encoding.Listed.Wire.Pull.Selection
open Schedule
variable {k p q : Nat} {d : Menus k}

/-- Reverse each local action index independently. This permutation is
used only in the proof. The emitted profile order stays fixed. -/
def mirror (j : Joint d) : Joint d := fun a => (j a).rev

theorem involution (j : Joint d) : mirror (mirror j) = j := by
  funext a
  exact Fin.rev_rev _

theorem perm (d : Menus k) :
    ((fullProfiles d).map mirror).Perm (fullProfiles d) := by
  have nd : ((fullProfiles d).map mirror).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp _ (fullProfiles_nodup d)
    intro a b h e
    apply h
    simpa only [involution] using congrArg mirror e
  apply (List.perm_ext_iff_of_nodup nd (fullProfiles_nodup d)).mpr
  intro j
  exact ⟨fun _ => mem_fullProfiles _ _,fun _ =>
    List.mem_map.mpr ⟨mirror j,mem_fullProfiles _ _,involution j⟩⟩

theorem paired (j : Joint d) :
    joint j + joint (mirror j) + 3*k ≤ 7*Listed.choices d := by
  have aux (xs : List (Fin k)) :
      (xs.map fun a => price (j a).val).sum +
      (xs.map fun a => price (mirror j a).val).sum + 3*xs.length ≤
      7*(xs.map fun a => (d a).val).sum := by
    induction xs with
    | nil => simp
    | cons a xs ih =>
      have h := linear (j a).val
      have g := linear (mirror j a).val
      have e : (mirror j a).val + (j a).val + 1 = (d a).val := by
        rw [mirror,Fin.val_rev]
        have := (j a).isLt
        omega
      simp only [List.map_cons,List.sum_cons,List.length_cons]
      omega
  simpa only [joint,Listed.choices,List.length_finRange] using aux (List.finRange k)

private theorem sum_perm {xs ys : List Nat} (h : xs.Perm ys) : xs.sum = ys.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [List.sum_cons,ih]
  | swap => simp only [List.sum_cons]; omega
  | trans _ _ a b => exact a.trans b

theorem paired_row (r : Row k p q) (tag : Fin k → Log) :
    2*row (model r tag) + entries r.menus * (3*k) ≤
      entries r.menus * (7*Listed.choices r.menus) := by
  have aux (xs : List r.Profile) :
      (xs.map joint).sum + ((xs.map mirror).map joint).sum + xs.length * (3*k) ≤
        xs.length * (7*Listed.choices r.menus) := by
    induction xs with
    | nil => simp
    | cons j xs ih =>
      have := paired j
      simp only [List.map_cons,List.sum_cons,List.length_cons]
      rw [Nat.succ_mul xs.length,Nat.succ_mul xs.length]
      omega
  have e := aux (fullProfiles r.menus)
  rw [sum_perm ((perm r.menus).map joint),fullProfiles_length] at e
  rw [row_eq,Nat.two_mul]
  exact e

end ATL.Encoding.Listed.Wire.Pull.Selection
