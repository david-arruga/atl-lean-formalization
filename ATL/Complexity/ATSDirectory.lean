import ATL.Complexity.ATSChange
import ATL.Encoding.ListedCompiler

/-! Number a finite ATS presented by enumerations of choices and
successor sets. The enumeration of a menu may repeat proposals.
Every profile has one common member by transport of the original
singleton law. Nothing here enumerates complete profiles. -/
namespace ATL.Complexity

def Numbering.ofList {α : Type} [DecidableEq α] (l : List α) (all : ∀ a, a ∈ l)
    (d : l.Nodup) : Numbering α l.length where
  encode a := ⟨l.idxOf a,List.idxOf_lt_length_iff.mpr (all a)⟩
  decode := l.get
  decode_encode a := List.getElem_idxOf _
  encode_decode i := by
    let j : Fin l.length := ⟨l.idxOf (l.get i),List.idxOf_lt_length_iff.mpr (all _)⟩
    have e : l.get j = l.get i := List.getElem_idxOf _
    have v := List.pairwise_iff_getElem.mp d
    change j = i
    rcases Nat.lt_trichotomy j.val i.val with h|h|h
    · exact False.elim (v _ _ j.isLt i.isLt h e)
    · exact Fin.ext h
    · exact False.elim (v _ _ i.isLt j.isLt h e.symm)

structure ATSDirectory {A S : Type} {p : Nat} (G : IndexedATS A S (Fin p)) (k q : Nat) where
  agents : Numbering A k
  points : Numbering S q
  labels : S → Fin p → Bool
  label : ∀ s i, labels s i = true ↔ G.label s i
  moves : (s : S) → (a : A) → List (G.Choice s a)
  covers : ∀ s a v, v ∈ moves s a
  dest : (s : S) → (a : A) → G.Choice s a → List S
  permits : ∀ s a v t, t ∈ dest s a v ↔ G.allows s a v t

namespace ATSDirectory
open Encoding
variable {A S : Type} {p k q : Nat} {G : IndexedATS A S (Fin p)} (D : ATSDirectory G k q)

def row (s : Fin q) : Listed.Row k p q where
  labels := Vector.ofFn (D.labels (D.points.decode s))
  moves i := (D.moves (D.points.decode s) (D.agents.decode i)).map fun v =>
    (D.dest (D.points.decode s) (D.agents.decode i) v).map D.points.encode
  positive i := by
    obtain ⟨v⟩ := G.available (D.points.decode s) (D.agents.decode i)
    rw [List.length_map]
    exact List.length_pos_of_mem (D.covers _ _ v)

def move (s : Fin q) (i : Fin k) (v : Fin ((D.row s).menus i).val) :
    G.Choice (D.points.decode s) (D.agents.decode i) :=
  (D.moves (D.points.decode s) (D.agents.decode i))[v.val]'(by
    have l := v.isLt
    simp only [Listed.Row.menus,row,List.length_map] at l
    exact l)

theorem onto (s : Fin q) (i : Fin k) (v : G.Choice (D.points.decode s) (D.agents.decode i)) :
    ∃ l, D.move s i l = v := by
  obtain ⟨j,e⟩ := List.mem_iff_get.mp (D.covers _ _ v)
  exact ⟨⟨j.val,by simp only [Listed.Row.menus,row,List.length_map]; exact j.isLt⟩,e⟩

theorem allows (s : Fin q) (i : Fin k) (v : Fin ((D.row s).menus i).val) (t : Fin q) :
    (D.row s).allows i v t ↔ G.allows (D.points.decode s) (D.agents.decode i)
      (D.move s i v) (D.points.decode t) := by
  rw [← D.permits]
  have hi : v.val < ((D.row s).moves i).length := v.isLt
  change t ∈ ((D.row s).moves i)[v.val]'hi ↔ _
  simp only [row,List.getElem_map,List.mem_map]
  constructor
  · rintro ⟨u,h,rfl⟩
    rw [Numbering.decode_encode]
    exact h
  · exact fun h => ⟨D.points.decode t,h,D.points.encode_decode t⟩

def expand (s : Fin q) (j : (D.row s).Profile) (a : A) :
    G.Choice (D.points.decode s) a :=
  (D.agents.decode_encode a) ▸ D.move s (D.agents.encode a) (j (D.agents.encode a))

theorem expand_decode (s : Fin q) (j : (D.row s).Profile) (i : Fin k) :
    D.expand s j (D.agents.decode i) = D.move s i (j i) := by
  have move_eq (b : Fin k) (e : b = i) (g : D.agents.decode b = D.agents.decode i) :
      (g ▸ D.move s b (j b) : G.Choice (D.points.decode s) (D.agents.decode i)) =
        D.move s i (j i) := by
    subst b
    rfl
  exact move_eq _ (D.agents.encode_decode i) (D.agents.decode_encode _)

theorem common (s : Fin q) (j : (D.row s).Profile) (t : Fin q) :
    (D.row s).common j t ↔
      t = D.points.encode (G.resolve (D.points.decode s) (D.expand s j)) := by
  constructor
  · intro h
    have f (a : A) : G.allows (D.points.decode s) a (D.expand s j a) (D.points.decode t) := by
      have u := (D.allows s (D.agents.encode a) _ t).mp (h (D.agents.encode a))
      rw [← D.expand_decode,Numbering.decode_encode] at u
      exact u
    have e := (G.singleton _ (D.expand s j) _).mp f
    exact (D.points.encode_decode t).symm.trans (congrArg D.points.encode e)
  · rintro rfl i
    rw [allows,Numbering.decode_encode,← D.expand_decode]
    exact ((G.singleton _ _ _).mpr rfl _)

theorem valid (s : Fin q) : (D.row s).Valid := fun j => ⟨_,D.common s j⟩

theorem target (s : Fin q) (j : (D.row s).Profile) :
    (D.row s).target s j = D.points.encode (G.resolve (D.points.decode s) (D.expand s j)) :=
  (D.common s j _).mp (((D.row s).singleton (D.valid s) s j _).mpr rfl)

end ATSDirectory
end ATL.Complexity
