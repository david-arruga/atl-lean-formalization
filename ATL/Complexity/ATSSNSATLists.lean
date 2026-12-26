import ATL.Complexity.ATSSNSAT
import ATL.Complexity.ATSClauseIndex

/-! Explicit state, player and local action domains. There are
(8n+3)p states, m+p+1 players and at most n+p+2 actions per player.
The local player names are reused at each of the p roots. -/
namespace ATL.Complexity.ATSSNSAT
variable {m n p : Nat}

def atLevel (r : Fin p) : ATSClauses.State n → State n p
  | none => .root r
  | some (j,b) => .pattern r j b

def block (n : Nat) (r : Fin p) : List (State n p) :=
  .negative r :: .middle r :: (ATSClauses.states n).map (atLevel r)

def states (n p : Nat) := (List.finRange p).flatMap (block n)

def level : State n p → Fin p
  | .root r | .negative r | .middle r | .pattern r _ _ => r

theorem mem_block (r : Fin p) (s : State n p) : s ∈ block n r ↔ level s = r := by
  constructor
  · intro h
    rcases List.mem_cons.mp h with rfl | h
    · rfl
    rcases List.mem_cons.mp h with rfl | h
    · rfl
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp h
    cases z <;> rfl
  · intro e
    subst r
    cases s with
    | negative r => exact .head _
    | middle r => exact .tail _ (.head _)
    | root r =>
      exact .tail _ (.tail _ (List.mem_map.mpr ⟨none,ATSClauses.all_states _,rfl⟩))
    | pattern r j b =>
      exact .tail _ (.tail _ (List.mem_map.mpr ⟨some (j,b),ATSClauses.all_states _,rfl⟩))

theorem all_states (s : State n p) : s ∈ states n p :=
  List.mem_flatMap.mpr ⟨level s,List.mem_finRange _,(mem_block ..).mpr rfl⟩

theorem block_length (n : Nat) (r : Fin p) : (block n r).length = 8*n+3 := by
  simp [block,ATSClauses.states_length]

theorem states_length (n p : Nat) : (states n p).length = (8*n+3)*p := by
  simp [states,List.length_flatMap,block_length,
    List.map_const',List.sum_replicate_nat,Nat.mul_comm]

theorem block_nodup (n : Nat) (r : Fin p) : (block n r).Nodup := by
  rw [block,List.nodup_cons,List.nodup_cons]
  refine ⟨?_,?_,?_⟩
  · intro h
    rcases List.mem_cons.mp h with h | h
    · contradiction
    obtain ⟨z,_,e⟩ := List.mem_map.mp h
    cases z <;> contradiction
  · intro h
    obtain ⟨z,_,e⟩ := List.mem_map.mp h
    cases z <;> contradiction
  · apply List.pairwise_map.mpr
    refine (ATSClauses.states_nodup n).imp ?_
    intro z w ne e
    apply ne
    cases z <;> cases w <;> simp_all [atLevel]
    exact ne (Prod.ext e.1 e.2)

theorem states_nodup (n p : Nat) : (states n p).Nodup := by
  apply List.pairwise_flatMap.mpr
  refine ⟨fun r _ => block_nodup n r,(List.nodup_finRange p).imp ?_⟩
  rintro r t ne s a _ b rfl
  exact ne (((mem_block ..).mp a).symm.trans ((mem_block ..).mp b))

def both (m p : Nat) : List (Var m p) :=
  (List.finRange m).map Sum.inl ++ (List.finRange p).map Sum.inr

theorem all_both (a : Var m p) : a ∈ both m p := by
  cases a <;> simp [both]

theorem both_length (m p : Nat) : (both m p).length = m+p := by simp [both]

theorem both_nodup (m p : Nat) : (both m p).Nodup := by
  rw [both,List.nodup_append]
  refine ⟨List.pairwise_map.mpr ?_,List.pairwise_map.mpr ?_,?_⟩
  · exact (List.nodup_finRange m).imp fun _ h => by cases h; contradiction
  · exact (List.nodup_finRange p).imp fun _ h => by cases h; contradiction
  · intro a ha b hb
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hb
    exact fun h => by cases h

def players (m p : Nat) : List (Player m p) := none :: (both m p).map some

theorem all_players (a : Player m p) : a ∈ players m p := by
  cases a <;> simp [players,all_both]

theorem players_length (m p : Nat) : (players m p).length = m+p+1 := by
  simp [players,both_length]

theorem players_nodup (m p : Nat) : (players m p).Nodup := by
  rw [players,List.nodup_cons]
  exact ⟨by simp,List.pairwise_map.mpr ((both_nodup m p).imp
    fun h e => h (Option.some.inj e))⟩

def actions (n : Nat) : (a : Player m p) → List (Action n a)
  | none => both n p
  | some _ => [false,true]

theorem all_actions (a : Player m p) (v : Action n a) : v ∈ actions n a := by
  cases a with
  | none => exact all_both v
  | some _ =>
    change Bool at v
    change v ∈ ([false,true] : List Bool)
    cases v <;> decide

theorem actions_positive (hn : 0 < n) (a : Player m p) :
    0 < (actions n a).length := by
  cases a with
  | none => change 0 < (both n p).length; rw [both_length]; omega
  | some _ => exact Nat.succ_pos _

theorem actions_bound (n : Nat) (a : Player m p) :
    (actions n a).length ≤ n+p+2 := by
  cases a with
  | none => change (both n p).length ≤ _; rw [both_length]; omega
  | some _ => exact Nat.le_add_left _ _

end ATL.Complexity.ATSSNSAT
