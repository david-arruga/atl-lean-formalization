import ATL.Complexity.DenseMachine

/-! Exact setup trace from empty storage. Each row has one dispatch
and one exit in addition to the dense menu reads. -/
namespace ATL.Complexity.DenseTrace
open Encoding ActiveMenus SharedTable WordPath DenseMachine
variable {k q p B : Nat} (d : Dense k q p)

def count (ss : List (Fin q)) := (ss.map fun s => d.targets[s.val].size).sum
def start : Reg q := .load ⟨Array.emptyWithCapacity q,0⟩

theorem single (s : Fin q) (a : Acc) (kb : k ≤ B) (qb : q ≤ B)
    (r : ∀ i : Fin k, d.menus[s.val][i.val].val ≤ B) (index : a.rows.size = s.val)
    (cap : a.m+d.targets[s.val].size ≤ B) :
    Path (machine d) B (.load a) (k+2)
      (.load ⟨a.rows.push (row d s),a.m+d.targets[s.val].size⟩) := by
  have h := digits d s a kb qb r (List.finRange k).reverse (Array.emptyWithCapacity k)
    (by simp) (by
      intro j hj
      rw [List.getElem_reverse,List.getElem_finRange]
      simp at hj ⊢
      omega)
  simp only [List.length_reverse,List.length_finRange,List.filterMap_reverse] at h
  have lt : a.rows.size < q := by omega
  refine .step rfl ⟨Nat.le_of_lt lt,qb,kb,by omega⟩ ?_
  simp only [machine,tick,dif_pos lt,show (⟨a.rows.size,lt⟩ : Fin q) = s from Fin.ext index]
  refine join (n := k) (m := 1) h (.step rfl ?_ (.refl _))
  refine ⟨lt,qb,?_,kb,cap⟩
  simp
  exact Nat.le_trans (List.length_filterMap_le _ _) (Nat.le_of_eq List.length_finRange)

theorem rows (kb : k ≤ B) (qb : q ≤ B)
    (r : ∀ (s : Fin q) (i : Fin k), d.menus[s.val][i.val].val ≤ B)
    (ss : List (Fin q)) (a : Acc) (cap : a.m+count d ss ≤ B)
    (ord : ∀ j (h : j < ss.length), ss[j].val = a.rows.size+j)
    (last : a.rows.size+ss.length = q) :
    Path (machine d) B (.load a) (ss.length*(k+2)+1)
      (.done ⟨(a.rows.toList ++ ss.map (row d)).toArray,a.m+count d ss⟩) := by
  induction ss generalizing a with
  | nil =>
    simp only [count,List.map_nil,List.sum_nil,List.length_nil,Nat.add_zero,
      List.append_nil,Array.toArray_toList,Nat.zero_mul] at cap last ⊢
    refine .step rfl ⟨by omega,qb,kb,cap⟩ ?_
    simp only [machine,tick,dif_neg (show ¬a.rows.size < q by omega)]
    exact .refl _
  | cons s ss ih =>
    have e : s.val = a.rows.size := ord 0 (by simp)
    have c : count d (s :: ss) = d.targets[s.val].size+count d ss := by simp [count]
    rw [c] at cap
    rw [List.length_cons] at last
    have h := single d s a kb qb (r s) e.symm (by omega)
    have t := ih ⟨a.rows.push (row d s),a.m+d.targets[s.val].size⟩ (by dsimp; omega)
      (by intro j hj; have := ord (j+1) (by simp [hj]); rw [List.getElem_cons_succ] at this
          simp only [Array.size_push]; omega) (by simp only [Array.size_push]; omega)
    simp only [Array.toList_push,List.append_assoc,List.singleton_append,Nat.add_assoc] at t
    rw [c,List.length_cons,Nat.succ_mul,List.map_cons,
      show ss.length*(k+2)+(k+2)+1 = (k+2)+(ss.length*(k+2)+1) by omega]
    exact join h t

end ATL.Complexity.DenseTrace
