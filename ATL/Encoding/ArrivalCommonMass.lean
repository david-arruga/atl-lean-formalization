import ATL.Encoding.ArrivalCommon
import ATL.Encoding.ListedProjectExpandSeparation

/-! Local reference and membership counts. A singleton and a larger
menu can coexist at the same state. Activity is measured per row. -/
namespace ATL.Encoding.Listed.Forward.Common
variable {k p u : Nat}

def refs (e : Entry k p u) :=
  ((List.finRange k).map fun a => if e.slots a = [] then 1 else 0).sum

def stored (e : Entry k p u) :=
  e.targets.length + ((List.finRange k).map fun a => mass (e.slots a)).sum

def inlineCount (e : Entry k p u) :=
  ((List.finRange k).map fun a => (e.slots a).length).sum

def localRefs (d : Table) := ((List.finRange d.keys.val).map fun i => refs (d.dict i)).sum

def memberships (d : Table) :=
  ((List.finRange d.keys.val).map fun i => stored (d.dict i)).sum

variable (x : GameInput) (s : State x)

abbrev degree := entries (x.rows s).menus
abbrev active := Active.count (x.rows s).menus
abbrev entry := pack (row x s)

theorem hit_count : (hits x s).length = degree x s := by
  erw [hits,List.length_map,FiniteCGS.length_jointProfiles]
  exact GameBounds.product_eq _

theorem slot_empty (a : Player x) :
    (entry x s).slots a = [] ↔ x.game.moveCount s a = 1 := by
  rw [entry,slot]
  split
  · simp [*]
  · simp [*,List.ne_nil_of_length_pos ((row x s).positive a)]

theorem reference_count : refs (entry x s) + active x s = x.players.val := by
  suffices ∀ l : List (Player x),
      (l.map fun a => if (entry x s).slots a = [] then 1 else 0).sum +
      (l.map (Active.mark (x.rows s).menus)).sum = l.length by
    exact (this (List.finRange _)).trans List.length_finRange
  intro l
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,List.length_cons]
    have he := slot_empty x s a
    have pos := x.game.moves_pos s a
    change _ + ((if 1 < x.game.moveCount s a then 1 else 0) + _) = _
    split
    · rename_i h; rw [if_neg (by have := he.mp h; omega)]; omega
    · rename_i h; rw [if_pos (by have := mt he.mpr h; omega)]; omega

theorem target_count : (entry x s).targets.length =
    if active x s < x.players.val then degree x s else 0 := by
  by_cases h : ∃ a : Player x, x.game.moveCount s a = 1
  · obtain ⟨a,ha⟩ := h
    have le := GameBounds.one_le_sum (List.finRange x.players.val)
      (fun b => if (entry x s).slots b = [] then 1 else 0) (List.mem_finRange a)
    rw [if_pos ((slot_empty x s a).mpr ha)] at le
    change 1 ≤ refs (entry x s) at le
    have := reference_count x s
    rw [entry,shared x s a ha,hit_count,if_pos (by omega)]
  · have zero : refs (entry x s) = 0 := by
      have ne (a : Player x) : (entry x s).slots a ≠ [] :=
        fun e => h ⟨a,(slot_empty x s a).mp e⟩
      simp [refs,ne,List.map_const']
    have none : select (row x s) = none := by
      apply List.find?_eq_none.mpr
      intro a _ e
      exact h ⟨a,(arity_eq x s a).symm.trans (beq_iff_eq.mp e)⟩
    have := reference_count x s
    rw [if_neg (by omega)]
    simp [entry,pack,none]

theorem slot_mass (a : Player x) :
    mass ((entry x s).slots a) = Active.mark (x.rows s).menus a * degree x s := by
  rw [entry,slot]
  change _ = (if 1 < x.game.moveCount s a then 1 else 0) * _
  have := x.game.moves_pos s a
  split
  · rw [if_neg (by omega),Nat.zero_mul]; rfl
  · rw [if_pos (by omega),Nat.one_mul,menu_mass,FiniteCGS.length_jointProfiles]
    exact GameBounds.product_eq _

theorem stored_count : stored (entry x s) =
    (if active x s < x.players.val then degree x s else 0) + active x s * degree x s := by
  rw [stored,target_count]
  congr 1
  unfold active Active.count
  generalize List.finRange x.players.val = l
  induction l with
  | nil => simp
  | cons a l ih => rw [List.map_cons,List.sum_cons,slot_mass,ih,List.map_cons,List.sum_cons,
      Nat.add_mul]

theorem literal_count : (row x s).weight = x.players.val * degree x s := by
  rw [weight,FiniteCGS.length_memberships]
  exact congrArg (x.players.val * ·) (GameBounds.product_eq _)

theorem all_single (h : ∀ a : Player x, x.game.moveCount s a = 1) :
    (∀ a, (entry x s).slots a = []) ∧ refs (entry x s) = x.players.val ∧
    stored (entry x s) = degree x s := by
  have z (a : Player x) := (slot_empty x s a).mpr (h a)
  have e : refs (entry x s) = x.players.val := by simp [refs,z,List.map_const']
  have := reference_count x s
  have pos := x.players.property
  refine ⟨z,e,?_⟩
  rw [stored_count,show active x s = 0 by omega,if_pos pos,Nat.zero_mul,Nat.add_zero]

theorem mixed (a b : Player x) (ha : x.game.moveCount s a = 1)
    (hb : 1 < x.game.moveCount s b) :
    (entry x s).slots a = [] ∧ (entry x s).targets = hits x s ∧
    (entry x s).slots b = (row x s).moves b ∧
    stored (entry x s) = (active x s + 1) * degree x s := by
  refine ⟨(slot_empty x s a).mpr ha,shared x s a ha,?_,?_⟩
  · rw [entry,slot,if_neg (by omega)]
  · rw [stored_count,← target_count,entry,shared x s a ha,hit_count,Nat.succ_mul,Nat.add_comm]

end ATL.Encoding.Listed.Forward.Common
