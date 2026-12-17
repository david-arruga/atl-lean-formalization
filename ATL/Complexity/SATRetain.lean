import ATL.Complexity.SATVirtual

/-! Stable selection by emitted word. Keep the first descriptor even
when a later occurrence spells the same word using a different prefix. -/
namespace ATL.Complexity.SATRetain
open Encoding SATVirtual SATIntervals
variable (x : FormulaInput)

private def later (a : Entry) (xs : List Entry) := xs.filter fun b => !(key x b == key x a)

def retain : List Entry → List Entry
  | [] => []
  | a :: xs => a :: retain (later x a xs)
termination_by xs => xs.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le ..)

theorem mapped (xs : List Entry) :
    (retain x xs).map (key x) = (xs.map (key x)).eraseDups := by
  match xs with
  | [] => rw [retain]; rfl
  | a :: xs =>
    rw [retain,List.map_cons,List.map_cons,List.eraseDups_cons,List.filter_map,mapped]
    rfl
termination_by xs.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le ..)

theorem stable (xs : List Entry) : (retain x xs).Sublist xs := by
  match xs with
  | [] => rw [retain]; exact .slnil
  | a :: xs =>
    rw [retain]
    exact .cons_cons _ ((stable _).trans (List.filter_sublist ..))
termination_by xs.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le ..)

theorem first (before after : List Entry) (e : Entry)
    (fresh : key x e ∉ before.map (key x)) :
    e ∈ retain x (before ++ e :: after) := by
  match before with
  | [] => simp [retain]
  | a :: xs =>
    simp only [List.map_cons,List.mem_cons,not_or] at fresh
    let f := fun b => !(key x b == key x a)
    have kept : f e = true := by simp [f,fresh.1]
    have rest : key x e ∉ (xs.filter f).map (key x) := by
      intro h
      obtain ⟨b,hb,eq⟩ := List.mem_map.mp h
      exact fresh.2 (List.mem_map.mpr ⟨b,(List.mem_filter.mp hb).1,eq⟩)
    rw [List.cons_append,retain,later,List.filter_append,List.filter_cons,if_pos kept]
    exact List.mem_cons_of_mem _ (first _ _ e rest)
termination_by before.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le ..)

def representatives := retain x (entries x)

theorem ordered : (representatives x).map (key x) =
    (TypeElimination.closure x.tree).map payload := by
  rw [representatives,mapped,SATVirtual.closure]

theorem unique : ((representatives x).map (key x)).Nodup := by
  rw [ordered,List.Nodup,List.pairwise_map]
  exact (TypeElimination.closure_size x.tree).1.imp (fun h eq => h (payload_inj.mp eq))

theorem size : (representatives x).length = (TypeElimination.closure x.tree).length ∧
    (representatives x).length ≤ 4*x.tree.decode.nodeCount := by
  have e := congrArg List.length (ordered x)
  simp only [List.length_map] at e
  exact ⟨e,Nat.le_trans (stable x _).length_le (count x)⟩

end ATL.Complexity.SATRetain
