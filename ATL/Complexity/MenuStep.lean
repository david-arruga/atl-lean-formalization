import ATL.Complexity.MenuCode

namespace ATL.Complexity.MenuStep
open MenuBanks MenuCode WordPath SharedTable ActiveMenus DirectoryScan
variable {k q p B : Nat} (d : Dense k q p) (s : Fin q)

theorem digit (m u n : Nat) (r : Row) (v : Array Entry)
    (kb : k ≤ B) (h : n < k) (cap : v.size < k) (b : d.menus[s.val][n].val ≤ B) :
    let x := d.menus[s.val][n]
    let y := keep n x
    Path cpu B (atTest d s (n+1) m (overlay r v) u) (4+3*y.toList.length)
      (atTest d s n m (overlay r (DenseMachine.add v y)) x.val) := by
  let x := d.menus[s.val][n]
  have e : menus d s n = x.val := by simp [menus,h,x]
  have one : 1 ≤ B := by omega
  have i : n ≤ B := by omega
  have a : v.size ≤ B := by omega
  have t : Path cpu B (atTest d s (n+1) m (overlay r v) u) 4
      ⟨if 1 < x.val then .player else .test,
        ⟨n,v.size,x.val,m,s.val,0,0⟩,memory d s (overlay r v)⟩ := by
    refine .step rfl ⟨Nat.zero_le _,show n+1 ≤ B by omega⟩ ?_
    change Path cpu B ⟨if 0 < n+1 then .previous else .length,_,_⟩ _ _
    rw [if_pos (Nat.succ_pos _),← e]
    have l : menus d s n ≤ B := by rw [e]; exact b
    exact .step rfl ⟨show n+1 ≤ B by omega,one,i⟩ (.step rfl ⟨i,l⟩
      (.step rfl ⟨one,l⟩ (.refl _)))
  dsimp only [keep]
  by_cases live : 2 ≤ x.val
  · rw [dif_pos live,DenseMachine.add,push]
    rw [if_pos (show 1 < x.val from live)] at t
    exact join (m := 3) t (.step rfl ⟨a,i⟩ (.step rfl ⟨a,b⟩
      (.step rfl ⟨a,one,show v.size+1 ≤ B by omega⟩ (.refl _))))
  · rw [dif_neg live,DenseMachine.add]
    rw [if_neg (show ¬1 < x.val from live)] at t
    exact t

theorem exit (m u : Nat) (r : Row) (qb : q ≤ B)
    (l : m+d.targets[s.val].size ≤ B) :
    Path cpu B (atTest d s 0 m r u) 4 (finish d s m r u) := by
  have e : lengths d s.val = d.targets[s.val].size := by simp [lengths,s.isLt]
  have h := s.isLt
  unfold finish
  rw [← e] at l ⊢
  have b : lengths d s.val ≤ B := by omega
  exact .step rfl ⟨Nat.zero_le _,Nat.zero_le _⟩
    (.step rfl ⟨show s.val ≤ B by omega,b⟩
    (.step rfl ⟨show m ≤ B by omega,b,l⟩
    (.step rfl ⟨show s.val ≤ B by omega,show 1 ≤ B by omega,show s.val+1 ≤ B by omega⟩
      (.refl _))))

end ATL.Complexity.MenuStep
