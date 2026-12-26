import ATL.Complexity.ATSClauseSize

/-! MC-011. Number variables, the clause challenger, the root
and all pattern locations by their positions in the proved lists.
Equality of patterns requires just three Boolean comparisons. -/
namespace ATL.Complexity.ATSClauses
open Encoding.Guarded
variable {m n : Nat}

@[instance_reducible] private def comparePattern (a b : Pattern) : Decidable (a = b) :=
  decidable_of_iff (a 0 = b 0 ∧ a 1 = b 1 ∧ a 2 = b 2) (by
    constructor
    · rintro ⟨e,f,g⟩
      funext i
      have u : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases u with rfl | rfl | rfl <;> assumption
    · rintro rfl
      exact ⟨rfl,rfl,rfl⟩)

attribute [local instance] comparePattern

theorem states_nodup (n : Nat) : (states n).Nodup := by
  rw [states,List.nodup_cons]
  refine ⟨by simp, List.pairwise_flatMap.mpr ⟨?_,?_⟩⟩
  · intro j _
    apply List.pairwise_map.mpr
    exact (Cube.vertices_nodup 3).imp fun {a b} h e => h (Prod.mk.inj (Option.some.inj e)).2
  · refine (List.nodup_finRange n).imp ?_
    intro i j h x a y b e
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp a
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp b
    exact h (Prod.mk.inj (Option.some.inj e)).1

theorem players_nodup (m : Nat) : (players m).Nodup := by
  rw [players,List.nodup_cons]
  refine ⟨by simp,List.pairwise_map.mpr ?_⟩
  exact (List.nodup_finRange m).imp fun {a b} h e => h (Option.some.inj e)

theorem players_length (m : Nat) : (players m).length = m+1 := by simp [players]

private theorem unique {α : Type} {xs : List α} (d : xs.Nodup)
    {i j : Fin xs.length} (e : xs.get i = xs.get j) : i = j := by
  have v := List.pairwise_iff_getElem.mp d
  rcases Nat.lt_trichotomy i.val j.val with h|h|h
  · exact False.elim (v _ _ i.isLt j.isLt h e)
  · exact Fin.ext h
  · exact False.elim (v _ _ j.isLt i.isLt h e.symm)

abbrev S (n : Nat) := Fin (states n).length
abbrev A (m : Nat) := Fin (players m).length

def encode (s : State n) : S n :=
  ⟨(states n).idxOf s,List.idxOf_lt_length_iff.mpr (all_states s)⟩

def player (a : Player m) : A m :=
  ⟨(players m).idxOf a,List.idxOf_lt_length_iff.mpr (all_players a)⟩

def decode (s : S n) := (states n).get s
def name (a : A m) := (players m).get a

theorem decode_encode (s : State n) : decode (encode s) = s :=
  List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (all_states s))

theorem name_player (a : Player m) : name (player a) = a :=
  List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (all_players a))

theorem encode_decode (s : S n) : encode (decode s) = s :=
  unique (states_nodup n) (decode_encode (decode s))

theorem player_name (a : A m) : player (name a) = a :=
  unique (players_nodup m) (name_player (name a))

end ATL.Complexity.ATSClauses
