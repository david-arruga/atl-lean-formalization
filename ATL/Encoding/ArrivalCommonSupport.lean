import ATL.Encoding.ArrivalCommonOutputBound

/-! A weaker certificate than exact restoration. At one key for each
source location, each player must see precisely the renamed set of hits
and at least as many proposals as before. No proposal order, target order,
multiplicity, partition, label contents or exact key numbering is assumed.
The injections may even leave extra states and players unused. -/
namespace ATL.Encoding.Listed.Forward.Common.Minimum

structure Support (x : GameInput) (d : Table) where
  atoms : x.atoms.val ≤ d.atoms.val
  code : Id x → Fin d.states.val
  faithful : ∀ i j, code i = code j → i = j
  player : Player x → Fin d.players.val
  different : ∀ a b, player a = player b → a = b
  key : State x → Fin d.keys.val
  count : ∀ s a, x.game.moveCount s a ≤ (resolve (d.dict (key s)) (player a)).length
  sees : ∀ s a t, t ∈ (resolve (d.dict (key s)) (player a)).flatten ↔
    t ∈ (hits x s).map code

namespace Support
variable {x : GameInput} {d : Table} (h : Support x d)
include h

theorem separate (s t : State x) (eq : h.key s = h.key t) : s = t := by
  let a : Player x := ⟨0,x.players.property⟩
  let j := fun b : Player x => (⟨0,x.game.moves_pos s b⟩ : Act x s b)
  let v := h.code (x.game.number (.hit s j))
  have hs : v ∈ (hits x s).map h.code :=
    List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨j,x.game.mem_jointProfiles s j,rfl⟩,rfl⟩
  have hp := (h.sees s a v).mpr hs
  rw [eq] at hp
  obtain ⟨u,hu,e⟩ := List.mem_map.mp ((h.sees t a v).mp hp)
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hu
  have en := x.game.number_inj (h.faithful _ _ e)
  cases en
  rfl

theorem pay (s : State x) (a : Player x) :
    degree x s ≤ mass (resolve (d.dict (h.key s)) (h.player a)) := by
  have nd : ((hits x s).map h.code).Nodup := by
    refine List.Pairwise.map h.code (R := fun i j => i ≠ j) (fun i j ne e => ne (h.faithful i j e)) ?_
    refine List.Pairwise.map (fun j => x.game.number (.hit s j)) ?_ (x.game.distinct_joint s)
    intro i j ne e
    have := x.game.number_inj e
    cases this
    exact ne rfl
  have le := subset_sum (fun _ => 1) _
    (resolve (d.dict (h.key s)) (h.player a)).flatten nd (fun _ m => (h.sees s a _).mpr m)
  simpa only [List.map_const',List.sum_replicate_nat,Nat.mul_one,List.length_map,List.length_flatten,hit_count,mass] using le

end Support

theorem sees_row (x : GameInput) (s : State x) (a : Player x) (t : Id x) :
    t ∈ ((row x s).moves a).flatten ↔ t ∈ hits x s := by
    rw [List.mem_flatten]
    constructor
    · rintro ⟨p,hp,ht⟩
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hp
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ht
      exact List.mem_map.mpr ⟨j,(List.mem_filter.mp hj).1,rfl⟩
    · intro ht
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ht
      exact ⟨proposal x s a (j a),List.mem_map.mpr ⟨_,List.mem_finRange _,rfl⟩,
        List.mem_map.mpr ⟨j,List.mem_filter.mpr ⟨hj,by simp; rfl⟩,rfl⟩⟩
def canonical (g : Bare.Game) : Support (Bare.attach g) (compact g) where
  atoms := Nat.le_refl _
  code i := i
  faithful _ _ h := h
  player a := a
  different _ _ h := h
  key s := s
  count s a := by
    let x := Bare.attach g
    change x.game.moveCount s a ≤ (resolve (entry x s) a).length
    rw [entry,recover_move,arity_eq]; exact Nat.le_refl _
  sees s a t := by
    let x := Bare.attach g
    change (t : Id x) ∈ (resolve (entry x s) a).flatten ↔ (t : Id x) ∈ (hits x s).map id
    rw [entry,recover_move,List.map_id]
    exact sees_row x s a t

end ATL.Encoding.Listed.Forward.Common.Minimum
