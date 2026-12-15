import ATL.Encoding.GameBounds

/-! Mixed-radix position in the canonical table. The first player is the
most significant digit, even when some menus have size one. -/
namespace ATL.Encoding.ProfileRank

variable {k q : Nat}

def rest {d : Menus (k+1)} (j : Joint d) : Joint (tailMenus d) := fun i => j i.succ

def rank : {k : Nat} → (d : Menus k) → Joint d → Nat
  | 0, _, _ => 0
  | _+1, d, j => (j 0).val * entries (tailMenus d) + rank (tailMenus d) (rest j)

theorem below (d : Menus k) (j : Joint d) : rank d j < entries d := by
  induction k with
  | zero => exact Nat.zero_lt_one
  | succ k ih =>
    rw [rank,entries,Nat.mul_comm (entries _)]
    have h := Nat.mul_le_mul_right (entries (tailMenus d)) (j 0).isLt
    rw [Nat.succ_mul] at h
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (ih _ _) _) h

theorem length_fixed {α β : Type} (xs : List α) (f : α → List β) (n : Nat)
    (len : ∀ a, (f a).length = n) : (xs.flatMap f).length = xs.length*n := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp [ih,len,Nat.succ_mul,Nat.add_comm]

theorem split_fin {n : Nat} (i : Fin n) :
    ∃ a b, List.finRange n = a ++ i :: b ∧ a.length = i.val := by
  have lt : i.val < (List.finRange n).length := by simp
  refine ⟨(List.finRange n).take i.val,(List.finRange n).drop (i.val+1),?_,?_⟩
  · have eq := (List.take_append_drop i.val (List.finRange n)).symm
    rw [List.drop_eq_getElem_cons lt,List.getElem_finRange] at eq
    exact eq
  · simp [Nat.min_eq_left (Nat.le_of_lt i.isLt)]

theorem position (d : Menus k) (j : Joint d) :
    ∃ a b, fullProfiles d = a ++ j :: b ∧ a.length = rank d j := by
  induction k with
  | zero =>
    have e : j = fun i => Fin.elim0 i := funext fun i => Fin.elim0 i
    exact ⟨[],[],by rw [e]; rfl,rfl⟩
  | succ k ih =>
    obtain ⟨a,b,eq,h⟩ := split_fin (j 0)
    obtain ⟨l,r,e,g⟩ := ih (tailMenus d) (rest j)
    let group := fun v => (fullProfiles (tailMenus d)).map (joinMove (d := d) v)
    have len (v) : (group v).length = entries (tailMenus d) := by
      simp [group,fullProfiles_length]
    have same : joinMove (d := d) (j 0) (rest j) = j :=
      funext (Fin.cases rfl fun _ => rfl)
    refine ⟨a.flatMap group ++ l.map (joinMove (d := d) (j 0)),
      r.map (joinMove (d := d) (j 0)) ++ b.flatMap group,?_,?_⟩
    · rw [fullProfiles_succ,eq,List.flatMap_append,List.flatMap_cons]
      change a.flatMap group ++ (group (j 0) ++ b.flatMap group) = _
      have mid : group (j 0) = l.map (joinMove (d := d) (j 0)) ++
          j :: r.map (joinMove (d := d) (j 0)) := by
        unfold group
        rw [e,List.map_append,List.map_cons,same]
      rw [mid]
      simp only [List.append_assoc,List.cons_append]
    · rw [List.length_append,length_fixed _ _ _ len,List.length_map,h,g,rank]

theorem at_rank (d : Menus k) (j : Joint d) :
    (fullProfiles d)[rank d j]? = some j := by
  obtain ⟨a,b,e,h⟩ := position d j
  rw [e,← h]
  simp

theorem injective (d : Menus k) (j l : Joint d) (e : rank d j = rank d l) : j = l := by
  have h := at_rank d j
  rw [e,at_rank] at h
  exact (Option.some.inj h).symm

/-- One forward traversal of the menus. The tail product in rank is
used for the proof, not for each step of this computation. -/
def accumulate : {k : Nat} → (d : Menus k) → Joint d → Nat → Nat
  | 0, _, _, a => a
  | _+1, d, j, a => accumulate (tailMenus d) (rest j) (a * (d 0).val + (j 0).val)

theorem accumulated (d : Menus k) (j : Joint d) (a : Nat) :
    accumulate d j a = a * entries d + rank d j := by
  induction k generalizing a with
  | zero => simp [accumulate,entries,rank]
  | succ k ih =>
    rw [accumulate,ih,Nat.add_mul,Nat.mul_assoc,Nat.add_assoc,entries,rank,
      Nat.mul_comm (d 0).val]

theorem from_zero (d : Menus k) (j : Joint d) : accumulate d j 0 = rank d j := by
  simp [accumulated]

theorem next_bound (d : Menus (k+1)) (j : Joint d) (a : Nat) :
    a ≤ a*(d 0).val + (j 0).val ∧ a*(d 0).val + (j 0).val ≤ accumulate d j a := by
  refine ⟨Nat.le_trans (Nat.le_mul_of_pos_right _ (d 0).property) (Nat.le_add_right ..),?_⟩
  rw [accumulate,accumulated]
  exact Nat.le_trans (Nat.le_mul_of_pos_right _ (entries_pos _)) (Nat.le_add_right ..)

end ATL.Encoding.ProfileRank
