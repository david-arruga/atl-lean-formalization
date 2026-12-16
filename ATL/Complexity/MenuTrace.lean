import ATL.Complexity.MenuController

namespace ATL.Complexity.MenuTrace
open MenuBanks SharedTable WordPath PathEmbedding MenuController
variable {k q p B : Nat} (d : Dense k q p) (t : MenuBanks.Table)
local notation "A" => machine d

def time (ss : List (Fin q)) := (ss.map fun s => MenuRow.time d s + 2).sum

theorem single (s : Fin q) (m : Nat) (kb : k ≤ B) (qb : q ≤ B)
    (bound : ∀ i : Fin k, d.menus[s.val][i.val].val ≤ B)
    (cap : m+d.targets[s.val].size ≤ B) :
    Path A B (.load s.val m (prepared d t s.val)) (MenuRow.time d s+2)
      (.load (s.val+1) (m+d.targets[s.val].size) (prepared d t (s.val+1))) := by
  let r := prepared d t s.val
  obtain ⟨w,h⟩ := MenuRow.path d s m (r s.val) kb qb bound cap
  have p := liftPath (call d s r qb) h
  have b := s.isLt
  have e := (MenuRow.bounds d s).2
  unfold MenuRow.time at e
  refine .step rfl ⟨Nat.le_of_lt b,qb,kb,by omega⟩ ?_
  simp only [machine,tick,dif_pos b,Fin.eta]
  refine join (m := 1) p (.step rfl ⟨by omega,?_⟩ ?_)
  · change s.val+1 ≤ B ∧ m+d.targets[s.val].size ≤ B ∧ (DenseMachine.row d s).size ≤ k
    omega
  · rw [← publish d t s]
    exact .refl _

theorem rows (kb : k ≤ B) (qb : q ≤ B)
    (bound : ∀ (s : Fin q) (i : Fin k), d.menus[s.val][i.val].val ≤ B)
    (ss : List (Fin q)) (i m : Nat) (cap : m+DenseTrace.count d ss ≤ B)
    (ord : ∀ j (h : j < ss.length), ss[j].val = i+j)
    (last : i+ss.length = q) :
    Path A B (.load i m (prepared d t i)) (time d ss+1)
      (.done (m+DenseTrace.count d ss) (prepared d t q)) := by
  induction ss generalizing i m with
  | nil =>
    simp only [List.length_nil,Nat.add_zero] at last
    subst i
    simp only [DenseTrace.count,List.map_nil,List.sum_nil,Nat.add_zero] at cap ⊢
    refine .step rfl ⟨Nat.le_refl _,qb,kb,cap⟩ ?_
    simp only [machine,tick,dif_neg (Nat.lt_irrefl _)]
    exact .refl _
  | cons s ss ih =>
    have e : s.val = i := ord 0 (by simp)
    subst i
    have c : DenseTrace.count d (s :: ss) = d.targets[s.val].size+DenseTrace.count d ss := by
      simp [DenseTrace.count]
    rw [c] at cap
    rw [List.length_cons] at last
    have a := single d t s m kb qb (bound s) (by omega)
    have z := ih (s.val+1) (m+d.targets[s.val].size) (by omega)
      (by intro j hj; have := ord (j+1) (by simp [hj]); rw [List.getElem_cons_succ] at this; omega)
      (by omega)
    rw [c,← Nat.add_assoc,show time d (s :: ss)+1 = MenuRow.time d s+2+(time d ss+1) by
      simp [time,Nat.add_assoc]]
    exact join a z

theorem bounds (ss : List (Fin q)) :
    ss.length*(4*k+6) ≤ time d ss ∧ time d ss ≤ ss.length*(7*k+6) := by
  induction ss with
  | nil => simp [time]
  | cons s ss ih =>
    have b := MenuRow.bounds d s
    simp only [time,List.length_cons,Nat.succ_mul,List.map_cons,List.sum_cons] at *
    omega

end ATL.Complexity.MenuTrace
