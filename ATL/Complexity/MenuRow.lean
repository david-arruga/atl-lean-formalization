import ATL.Complexity.MenuStep

/-! Exact time from a decreasing sequence of absolute menu addresses.
The final handle describes both the written prefix and untouched tail. -/
namespace ATL.Complexity.MenuRow
open MenuBanks MenuCode WordPath SharedTable ActiveMenus DirectoryScan
variable {k q p B : Nat} (d : Dense k q p) (s : Fin q)

def select (l : List (Fin k)) := l.filterMap fun i => keep i.val d.menus[s.val][i.val]

theorem digits (m : Nat) (r : Row) (kb : k ≤ B)
    (bound : ∀ i : Fin k, d.menus[s.val][i.val].val ≤ B)
    (l : List (Fin k)) (v : Array Entry) (u : Nat) (cap : v.size+l.length ≤ k)
    (ord : ∀ j (h : j < l.length), l[j].val+j+1 = l.length) :
    ∃ w, Path cpu B (atTest d s l.length m (overlay r v) u)
      (4*l.length+3*(select d s l).length)
      (atTest d s 0 m (overlay r (v.toList ++ select d s l).toArray) w) := by
  induction l generalizing v u with
  | nil =>
    simp [select]
    exact ⟨u,.refl _⟩
  | cons i l ih =>
    have e : i.val = l.length := by have := ord 0 (by simp); simp at this; exact this
    have hi : l.length < k := by omega
    rw [List.length_cons] at cap ⊢
    let x := d.menus[s.val][i.val]
    let a := keep i.val x
    let y := DenseMachine.add v a
    have hv : y.size+l.length ≤ k := by
      unfold y
      cases a <;> simp only [DenseMachine.add,Array.size_push] <;> omega
    obtain ⟨w,t⟩ := ih y x.val hv (by
      intro j hj
      have f := ord (j+1) (by simp [hj])
      rw [List.getElem_cons_succ,List.length_cons] at f
      omega)
    have h := MenuStep.digit d s m u l.length r v kb hi (by omega) (by
      simpa only [e] using bound i)
    have eq : d.menus[s.val][l.length] = x := by simp [x,e]
    rw [eq] at h
    dsimp only at h
    rw [show keep l.length x = a by unfold a; rw [e]] at h
    have split : select d s (i :: l) = a.toList ++ select d s l := by
      simp only [select,List.filterMap_cons]
      unfold a x; cases keep i.val d.menus[s.val][i.val] <;> rfl
    have list : y.toList = v.toList ++ a.toList := by
      unfold y
      cases a <;> simp [DenseMachine.add]
    rw [list,List.append_assoc,← split] at t
    have len := congrArg List.length split
    rw [List.length_append] at len
    rw [show 4*(l.length+1)+3*(select d s (i :: l)).length =
      (4+3*a.toList.length)+(4*l.length+3*(select d s l).length) by omega]
    exact ⟨w,join h t⟩

def time := 4*k+3*(DenseMachine.row d s).size+4

theorem path (m : Nat) (r : Row) (kb : k ≤ B) (qb : q ≤ B)
    (bound : ∀ i : Fin k, d.menus[s.val][i.val].val ≤ B)
    (cap : m+d.targets[s.val].size ≤ B) :
    ∃ w, Path cpu B (start d s m r) (time d s)
      (finish d s m (overlay r (DenseMachine.row d s)) w) := by
  obtain ⟨w,h⟩ := digits d s m r kb bound (List.finRange k).reverse #[] 0
    (by simp) (by
      intro j hj
      rw [List.getElem_reverse,List.getElem_finRange]
      simp at hj ⊢
      omega)
  simp only [select,List.length_reverse,List.length_finRange,List.filterMap_reverse,
    List.nil_append] at h
  rw [empty,time,DenseMachine.row,scan,List.size_toArray,List.length_reverse]
  exact ⟨w,join h (MenuStep.exit _ _ _ _ _ qb cap)⟩

theorem bounds : 4*k+4 ≤ time d s ∧ time d s ≤ 7*k+4 := by
  simp only [time,DenseMachine.row,scan,List.size_toArray,List.length_reverse]
  have h := List.length_filterMap_le (fun i : Fin k => keep i.val d.menus[s.val][i.val])
    (List.finRange k)
  rw [List.length_finRange] at h
  omega

end ATL.Complexity.MenuRow
