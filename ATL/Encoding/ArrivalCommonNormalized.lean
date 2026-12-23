import ATL.Encoding.ArrivalCommonExtensional

/-! Compare the actual normalized menus of two numbered sources.
Normalization orders destinations by their current names. Recompute that
order after a renaming, then compare the families up to permutation. -/
namespace ATL.Encoding.Listed.Forward.Common.Minimum

section
variable {u v : Nat} (f : Fin u → Fin v)

theorem image_support (p : List (Fin u)) :
    Sets.support ((Sets.support p).map f) = Sets.support (p.map f) := by
  apply (Sets.same _ _).mpr
  intro t
  simp only [List.mem_map,Sets.member]

theorem image_occurs (xs : List (List (Fin u))) (q : List (Fin v)) :
    q ∈ Sets.moves ((Sets.moves xs).map (List.map f)) ↔
      ∃ p ∈ xs, Sets.support (p.map f) = q := by
  rw [Sets.occurs,List.mem_map]
  constructor
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ((Sets.occurs _ _).mp hz)
    exact ⟨p,hp,(image_support f p).symm⟩
  · rintro ⟨p,hp,rfl⟩
    have m := (Sets.occurs xs _).mpr (List.mem_map_of_mem (f := Sets.support) hp)
    exact ⟨_,List.mem_map_of_mem (f := List.map f) m,image_support f p⟩

theorem transport (xs : List (List (Fin u))) (ys : List (List (Fin v))) :
    (Sets.moves ((Sets.moves xs).map (List.map f))).Perm (Sets.moves ys) ↔
      (∀ p ∈ xs, ∃ q ∈ ys, ∀ t, t ∈ q ↔ t ∈ p.map f) ∧
      (∀ q ∈ ys, ∃ p ∈ xs, ∀ t, t ∈ q ↔ t ∈ p.map f) := by
  rw [List.perm_ext_iff_of_nodup (Sets.family _) (Sets.family _)]
  simp only [image_occurs]
  conv => lhs; simp only [Sets.occurs,List.mem_map]
  constructor
  · intro h
    constructor
    · intro p hp
      obtain ⟨q,hq,e⟩ := (h _).mp ⟨p,hp,rfl⟩
      exact ⟨q,hq,(Sets.same _ _).mp e⟩
    · intro q hq
      obtain ⟨p,hp,e⟩ := (h _).mpr ⟨q,hq,rfl⟩
      exact ⟨p,hp,(Sets.same _ _).mp e.symm⟩
  · rintro ⟨forth,back⟩ z
    constructor
    · rintro ⟨p,hp,rfl⟩
      obtain ⟨q,hq,e⟩ := forth p hp
      exact ⟨q,hq,(Sets.same _ _).mpr e⟩
    · rintro ⟨q,hq,rfl⟩
      obtain ⟨p,hp,e⟩ := back q hq
      exact ⟨p,hp,((Sets.same _ _).mpr e).symm⟩

end

def Agrees (x : GameInput) (d : Table) (code : Id x → Fin d.states.val)
    (player : Player x → Fin d.players.val) : Prop :=
  ∀ s a, let i := x.game.number (.start s)
    let src := ((Sets.normalize (output x)).rows i).moves a
    let dst := ((Sets.normalize (Bare.expand (restore d))).rows (code i)).moves (player a)
    (Sets.moves (src.map (List.map code))).Perm dst

variable {x : GameInput} {d : Table} {code : Id x → Fin d.states.val}
    {player : Player x → Fin d.players.val}

theorem agrees_iff : Agrees x d code player ↔
    ∀ s a, let ys := resolve (d.dict (d.ref (code (x.game.number (.start s))))) (player a)
      (∀ i : Act x s a, ∃ q ∈ ys, ∀ t, t ∈ q ↔ t ∈ (proposal x s a i).map code) ∧
      (∀ q ∈ ys, ∃ i : Act x s a, ∀ t, t ∈ q ↔ t ∈ (proposal x s a i).map code) := by
  apply forall_congr'
  intro s
  apply forall_congr'
  intro a
  let i := x.game.number (.start s)
  let ys := resolve (d.dict (d.ref (code i))) (player a)
  change (Sets.moves ((Sets.moves ((row x (project x i)).moves a)).map (List.map code))).Perm
    (Sets.moves ys) ↔ _
  rw [show project x i = s from Forward.start x s,transport]
  constructor
  · rintro ⟨h,b⟩
    refine ⟨fun j => h _ (List.mem_map.mpr ⟨j,List.mem_finRange j,rfl⟩),?_⟩
    intro q hq
    obtain ⟨p,hp,e⟩ := b q hq
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hp
    exact ⟨j,e⟩
  · rintro ⟨h,b⟩
    constructor
    · intro p hp
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hp
      exact h j
    · intro q hq
      obtain ⟨j,e⟩ := b q hq
      exact ⟨_,List.mem_map.mpr ⟨j,List.mem_finRange j,rfl⟩,e⟩

def ofAgrees (atoms : x.atoms.val ≤ d.atoms.val)
    (faithful : ∀ i j, code i = code j → i = j)
    (different : ∀ a b, player a = player b → a = b)
    (h : Agrees x d code player) : Match x d where
  atoms := atoms
  code := code
  faithful := faithful
  player := player
  different := different
  forth s a := ((agrees_iff.mp h) s a).1
  back s a := ((agrees_iff.mp h) s a).2

theorem Match.agrees (m : Match x d) : Agrees x d m.code m.player :=
  agrees_iff.mpr fun s a => ⟨m.forth s a,m.back s a⟩

end ATL.Encoding.Listed.Forward.Common.Minimum
