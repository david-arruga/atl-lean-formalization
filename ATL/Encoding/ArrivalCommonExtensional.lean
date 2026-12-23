import ATL.Encoding.ArrivalCommonSupportBound

/-! Transporting each arrival menu as a set of sets suffices for
minimality. Only the start rows are inspected. Neither duplicate moves
nor repetitions within a move affect the matching hypotheses. -/
namespace ATL.Encoding.Listed.Forward.Common.Minimum

structure Match (x : GameInput) (d : Table) where
  atoms : x.atoms.val ≤ d.atoms.val
  code : Id x → Fin d.states.val
  faithful : ∀ i j, code i = code j → i = j
  player : Player x → Fin d.players.val
  different : ∀ a b, player a = player b → a = b
  forth : ∀ s a (i : Act x s a),
    ∃ p ∈ resolve (d.dict (d.ref (code (x.game.number (.start s))))) (player a),
      ∀ t, t ∈ p ↔ t ∈ (proposal x s a i).map code
  back : ∀ s a, ∀ p ∈ resolve (d.dict (d.ref (code (x.game.number (.start s))))) (player a),
    ∃ i : Act x s a, ∀ t, t ∈ p ↔ t ∈ (proposal x s a i).map code

namespace Match
variable {x : GameInput} {d : Table} (h : Match x d) (s : State x) (a : Player x)

abbrev key := d.ref (h.code (x.game.number (.start s)))
abbrev menu := resolve (d.dict (h.key s)) (h.player a)

theorem count : x.game.moveCount s a ≤ (h.menu s a).length := by
  have pick (i : Act x s a) : ∃ j : Fin (h.menu s a).length,
      ∀ t, t ∈ (h.menu s a).get j ↔ t ∈ (proposal x s a i).map h.code := by
    obtain ⟨p,hp,e⟩ := h.forth s a i
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hp
    exact ⟨j,e⟩
  let f (i : Act x s a) := Classical.choose (pick i)
  apply key_count f
  intro i j eq
  obtain ⟨u,hu⟩ := x.game.toModel.cell_nonempty s a i
  have m : x.game.number u ∈ proposal x s a i :=
    (member ..).mpr (by rw [x.game.lookup_number]; exact hu)
  have p : h.code (x.game.number u) ∈ (h.menu s a).get (f i) :=
    (Classical.choose_spec (pick i) _).mpr (List.mem_map.mpr ⟨_,m,rfl⟩)
  rw [eq] at p
  obtain ⟨v,hv,e⟩ := List.mem_map.mp ((Classical.choose_spec (pick j) _).mp p)
  rw [h.faithful _ _ e,member,x.game.lookup_number] at hv
  exact x.game.toModel.cell_unique hu hv

theorem sees (t : Fin d.states.val) :
    t ∈ (h.menu s a).flatten ↔ t ∈ (hits x s).map h.code := by
  rw [List.mem_flatten]
  constructor
  · rintro ⟨p,hp,ht⟩
    obtain ⟨i,e⟩ := h.back s a p hp
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ((e t).mp ht)
    exact List.mem_map.mpr ⟨v,(sees_row x s a v).mp
      (List.mem_flatten.mpr ⟨_,List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩,hv⟩),rfl⟩
  · intro ht
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ht
    obtain ⟨p,hp,hm⟩ := List.mem_flatten.mp ((sees_row x s a v).mpr hv)
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hp
    obtain ⟨q,hq,e⟩ := h.forth s a i
    exact ⟨q,hq,(e _).mpr (List.mem_map.mpr ⟨_,hm,rfl⟩)⟩

def support : Support x d :=
  ⟨h.atoms,h.code,h.faithful,h.player,h.different,h.key,h.count,h.sees⟩

theorem bound {g : Bare.Game} (m : Match (Bare.attach g) d) :
    (encode (compact g)).length ≤ (encode d).length :=
  m.support.bound

theorem at_start (g : Bare.Game) (s : State (Bare.attach g)) (a : Player (Bare.attach g)) :
    let x := Bare.attach g
    let d := compact g
    resolve (d.dict (d.ref (x.game.number (.start s)))) a = (row x s).moves a := by
  let x := Bare.attach g
  change resolve (entry x (project x (x.game.number (.start s)))) a = (row x s).moves a
  rw [Forward.start,entry,recover_move]

def original (g : Bare.Game) : Match (Bare.attach g) (compact g) where
  atoms := Nat.le_refl _
  code i := i
  faithful _ _ e := e
  player i := i
  different _ _ e := e
  forth s a i := by
    let x := Bare.attach g
    refine ⟨proposal x s a i,?_,?_⟩
    · exact (at_start g s a).symm ▸ (show proposal x s a i ∈ (row x s).moves a from
        List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩)
    · intro t
      exact (show ∀ (l : List (Id x)) (u : Id x), u ∈ l ↔ u ∈ l.map id by simp) _ t
  back s a p hp := by
    let x := Bare.attach g
    have m : p ∈ (row x s).moves a := (at_start g s a) ▸ hp
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp m
    exact ⟨i,(show ∀ (l : List (Id x)) (u : Id x), u ∈ l ↔ u ∈ l.map id by simp) _⟩

end Match
end ATL.Encoding.Listed.Forward.Common.Minimum
