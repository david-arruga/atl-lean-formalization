import ATL.Complexity.ATSClauseLists

/-! MC-011. Polynomial output size for named proposals. This is
a storage bound. A numbered writer and its running time are separate
obligations in the complexity reduction. -/
namespace ATL.Complexity.ATSClauses
variable {m n : Nat} (x : Instance m n)

def label : State n → Bool
  | none => false
  | some (l,b) => (List.finRange 3).any fun i => b i == (x.clause l i).2

theorem label_iff (s : State n) : label x s = true ↔ marked x s := by
  cases s with
  | none => simp [label,marked]
  | some z => obtain ⟨l,b⟩ := z; simp [label,marked,matchesSign]

def players (m : Nat) : List (Player m) := none :: (List.finRange m).map some

theorem all_players (a : Player m) : a ∈ players m := by
  cases a <;> simp [players]

structure Data (n : Nat) where
  atom : Bool
  proposals : List (List (List (State n)))

def data (s : State n) : Data n := ⟨label x s,(players m).map (menu x s)⟩

def table := (states n).map fun s => (s,data x s)

theorem read (s : State n) : (s,data x s) ∈ table x :=
  List.mem_map.mpr ⟨s,all_states s,rfl⟩

def storage (d : Data n) :=
  2+(d.proposals.map fun r => 1+(r.map fun l => 1+l.length).sum).sum

def total := ((table x).map fun z => storage z.2).sum

private theorem scale {α : Type} (xs : List α) (f : α → Nat) (b : Nat) (h : ∀ i, f i ≤ b) :
    (xs.map f).sum ≤ xs.length*b := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add ih (h i)

theorem list_bound (s : State n) (a : Player m) (v : Action n a) :
    (list x s a v).length ≤ 8*n+1 := by
  cases s with
  | none =>
    rw [list,← states_length]
    exact List.length_filter_le _ _
  | some z => exact Nat.succ_pos _

theorem menu_bound (s : State n) (a : Player m) :
    ((menu x s a).map fun l => 1+l.length).sum ≤ (n+2)*(8*n+2) := by
  rw [menu,List.map_map]
  apply Nat.le_trans (scale _ _ (8*n+2) ?_)
  · apply Nat.mul_le_mul_right
    cases a with
    | none => exact Nat.le_trans (Nat.le_of_eq (List.length_finRange (n:=n))) (by omega)
    | some _ => exact Nat.le_add_left _ _
  · intro v
    have := list_bound x s a v
    simp only [Function.comp_def]
    omega

theorem row_bound (s : State n) :
    storage (data x s) ≤ 2+(m+1)*(1+(n+2)*(8*n+2)) := by
  have e : (players m).length = m+1 := by simp [players]
  simp only [storage,data,List.map_map,Function.comp_def]
  rw [← e]
  exact Nat.add_le_add_left (scale _ _ _ (fun a => Nat.add_le_add_left (menu_bound x s a) _)) _

theorem polynomial :
    total x ≤ (8*n+1)*(2+(m+1)*(1+(n+2)*(8*n+2))) := by
  simp only [total,table,List.map_map,Function.comp_def]
  exact Nat.le_trans (scale _ _ _ (row_bound x)) (by rw [states_length]; exact Nat.le_refl _)

end ATL.Complexity.ATSClauses
