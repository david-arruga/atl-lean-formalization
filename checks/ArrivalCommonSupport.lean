import ATL.Encoding.ArrivalCommonExtensional

namespace ATL.Checks.ArrivalCommonSupport
open Encoding Encoding.Listed Encoding.Listed.Forward Common Common.Minimum

def repeatMenu {u : Nat} (xs : List (List (Fin u))) :=
  (xs.reverse ++ xs).map fun p => p.reverse ++ p

def repeatEntry {k p u : Nat} (e : Entry k p u) : Entry k p u :=
  ⟨e.labels,[],fun a => repeatMenu (resolve e a)⟩

def expandSlots (d : Common.Table) : Common.Table :=
  {d with dict := fun i => repeatEntry (d.dict i)}

theorem resolve_repeat {k p u : Nat} (e : Entry k p u) (a : Fin k) :
    resolve (repeatEntry e) a = repeatMenu (resolve e a) := by
  have n : 0 < (resolve e a).length := (unpack e).positive a
  have ne := List.ne_nil_of_length_pos n
  have nz : (repeatEntry e).slots a ≠ [] := by simp [repeatEntry,repeatMenu,ne]
  rw [Common.resolve,if_neg nz]
  rfl

theorem member {u : Nat} (p : List (Fin u)) (t : Fin u) :
    t ∈ p.reverse ++ p ↔ t ∈ p := by simp

def duplicate {x : GameInput} {d : Common.Table} (h : Match x d) :
    Match x (expandSlots d) where
  atoms := h.atoms
  code := h.code
  faithful := h.faithful
  player := h.player
  different := h.different
  forth s a i := by
    obtain ⟨p,hp,e⟩ := h.forth s a i
    refine ⟨p.reverse ++ p,?_,fun t => (member _ t).trans (e t)⟩
    change p.reverse ++ p ∈ resolve (repeatEntry (d.dict (h.key s))) (h.player a)
    rw [resolve_repeat]
    exact List.mem_map.mpr ⟨p,List.mem_append.mpr (.inr hp),rfl⟩
  back s a p hp := by
    change p ∈ resolve (repeatEntry (d.dict (h.key s))) (h.player a) at hp
    rw [resolve_repeat] at hp
    obtain ⟨l,m,rfl⟩ := List.mem_map.mp hp
    obtain ⟨i,e⟩ := h.back s a l (by simpa using m)
    exact ⟨i,fun t => (member _ t).trans (e t)⟩

example (g : Bare.Game) :
    (Common.encode (compact g)).length ≤ (Common.encode (expandSlots (compact g))).length :=
  (duplicate (Match.original g)).bound

def trial (g : Bare.Game) : Bool :=
  let d := compact g
  let e := expandSlots d
  let w := Common.encode e
  (Common.encode d).length < w.length && (Common.read w).isSome &&
    (List.finRange d.keys.val).all fun i => (List.finRange d.players.val).all fun a =>
      let before := resolve (d.dict i) a
      let after := resolve (e.dict i) a
      after.length == 2*before.length && mass after == 4*mass before

#guard (List.range 7).all fun n => trial (Common.family n)
#guard (List.range 9).all fun n => trial (Pipeline.single n)
#print axioms ATL.Encoding.Listed.Forward.Common.Minimum.Match.bound
#print axioms ATL.Encoding.Listed.Forward.Common.Minimum.support_obstruction
end ATL.Checks.ArrivalCommonSupport
