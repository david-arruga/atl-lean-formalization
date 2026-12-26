import ATL.Encoding.GuardedLayers

/-! REP-005(1). An indexed menu is accessed at the absolute index
k−n. A singleton layer needs only one branch. The cost of the other
layers telescopes against the increase in the number of profiles. -/
namespace ATL.Encoding.Guarded.Active
variable {k : Nat}

def first (n : Nat) (h : n+1 ≤ k) : Fin k := ⟨k-(n+1),by omega⟩

def generate (base : Menus k) : (n : Nat) → n ≤ k → Bill (List (Guard k))
  | 0, _ => ⟨[.top],4⟩
  | n+1,h =>
    let t := generate base n (Nat.le_of_succ_le h)
    let a := first n h
    let b := (base a).val
    if b = 1 then ⟨t.out,t.cost+7⟩
    else
      let g := blocks a t.out (List.finRange b)
      ⟨g.out,t.cost+g.cost+7⟩

private theorem telescopes (b m : Nat) (hb : 2 ≤ b) (hm : 0 < m) :
    24*m + (5*m+7)*b ≤ 24*(m*b) := by
  have t := Nat.mul_le_mul_right m hb
  rw [Nat.mul_comm b] at t
  have v := Nat.le_mul_of_pos_left b hm
  rw [Nat.add_mul,Nat.mul_assoc]
  omega

theorem suffix (base : Menus k) (n : Nat) (h : n ≤ k) (d : Menus n) (f : Fin n → Fin k)
    (arity : ∀ i, (base (f i)).val = (d i).val) (atIndex : ∀ i, (f i).val = k-n+i.val) :
    (generate base n h).out = keys d f ∧
    (generate base n h).cost ≤ 9*n+24*entries d := by
  induction n with
  | zero => exact ⟨rfl,by change 4 ≤ 24; decide⟩
  | succ n ih =>
    let t := generate base n (Nat.le_of_succ_le h)
    let m := entries (tailMenus d)
    have ih' := ih (Nat.le_of_succ_le h) (tailMenus d) (fun i => f i.succ)
      (fun i => arity i.succ) (fun i => by rw [atIndex,Fin.val_succ]; omega)
    have u : first n h = f 0 := Fin.ext (atIndex 0).symm
    have ts : t.out = keys (tailMenus d) (fun i => f i.succ) := ih'.1
    have tc : t.cost ≤ 9*n + 24*m := ih'.2
    have tl : t.out.length = m := ts ▸ keys_len _ _
    have c := (blocks_spec (f 0) t.out (List.finRange (d 0).val)).2
    rw [tl,List.length_finRange] at c
    rw [layer,generate]
    rw [u]
    rw [arity 0]
    simp only [← ts,entries]
    split
    · rename_i e
      simp only [e,Nat.mul_one]
      exact ⟨rfl,by change t.cost+7 ≤ 9*(n+1)+24*m; omega⟩
    · rename_i e
      have l := (d 0).property
      have z := telescopes (d 0).val m (by omega) (entries_pos _)
      refine ⟨rfl,?_⟩
      change t.cost+(blocks (f 0) t.out (List.finRange (d 0).val)).cost+7 ≤
        9*(n+1)+24*(m*(d 0).val)
      omega

theorem generation (d : Menus k) :
    (generate d k (Nat.le_refl _)).out = keys d id ∧
    (generate d k (Nat.le_refl _)).cost ≤ 9*k+24*entries d :=
  suffix d k (Nat.le_refl _) d id (fun _ => rfl) (fun _ => by simp)

end ATL.Encoding.Guarded.Active
