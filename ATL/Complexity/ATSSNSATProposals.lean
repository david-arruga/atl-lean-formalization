import ATL.Complexity.ATSSNSATGame
import ATL.Complexity.ATSSNSATLists

/-! Materialized proposals. Store state indices, two labels, one menu
per player and one list per action. The estimate counts every listed
destination, including repeated identical proposals. -/
namespace ATL.Complexity.ATSSNSAT
variable {m n p : Nat} (x : Instance m n p)

def list (s : State n p) (a : Player m p) (v : Action n a) :=
  (states n p).filter (allowed x s a v)

theorem list_iff (s : State n p) (a : Player m p) (v : Action n a) (t : State n p) :
    t ∈ list x s a v ↔ (system x).allows s a v t := by
  rw [list,List.mem_filter]
  exact and_iff_right (all_states t)

def menu (s : State n p) (a : Player m p) := (actions n a).map (list x s a)

theorem menu_iff (s : State n p) (a : Player m p) (ys : List (State n p)) :
    ys ∈ menu x s a ↔ ∃ v, list x s a v = ys := by
  simp only [menu,List.mem_map,all_actions,true_and]

def proposals (s : State n p) := (players m p).map (menu x s)

def table := (states n p).map fun s =>
  (s,label x s 0,label x s 1,proposals x s)

def storage (ms : List (List (List (State n p)))) :=
  3 + (ms.map fun r => 1+(r.map fun l => 1+l.length).sum).sum

def total := ((table x).map fun z => storage z.2.2.2).sum

private theorem scale {α : Type} (xs : List α) (f : α → Nat) (b : Nat) (h : ∀ i, f i ≤ b) :
    (xs.map f).sum ≤ xs.length*b := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add ih (h i)

theorem list_bound (s : State n p) (a : Player m p) (v : Action n a) :
    (list x s a v).length ≤ (8*n+3)*p := by
  rw [← states_length]
  exact List.length_filter_le _ _

theorem menu_bound (s : State n p) (a : Player m p) :
    ((menu x s a).map fun l => 1+l.length).sum ≤ (n+p+2)*(1+(8*n+3)*p) := by
  rw [menu,List.map_map]
  apply Nat.le_trans (scale _ _ (1+(8*n+3)*p) ?_)
  · exact Nat.mul_le_mul_right _ (actions_bound n a)
  · exact fun v => Nat.add_le_add_left (list_bound x s a v) _

theorem row_bound (s : State n p) :
    storage (proposals x s) ≤ 3+(m+p+1)*(1+(n+p+2)*(1+(8*n+3)*p)) := by
  simp only [storage,proposals,List.map_map,Function.comp_def]
  rw [← players_length]
  exact Nat.add_le_add_left (scale _ _ _ (fun a => Nat.add_le_add_left (menu_bound x s a) _)) _

theorem polynomial :
    total x ≤ ((8*n+3)*p)*(3+(m+p+1)*(1+(n+p+2)*(1+(8*n+3)*p))) := by
  simp only [total,table,List.map_map,Function.comp_def]
  exact Nat.le_trans (scale _ _ _ (row_bound x)) (by rw [states_length]; exact Nat.le_refl _)

end ATL.Complexity.ATSSNSAT
