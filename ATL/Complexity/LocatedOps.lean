import ATL.Complexity.RegionTape

/-! Pair each reversed address with a full instruction prefix. This
exposes the mask or atom field to a physical reader without an oracle. -/
namespace ATL.Complexity.LocatedOps
open Encoding Instructions ProgramIndex OpPositions

variable {k p : Nat}

inductive Aligned (w : Word) : List Nat → List (Op k p) → Prop
  | nil : Aligned w [] []
  | cons {i : Nat} {o : Op k p} {is os} (suffix : ∃ r, w.drop i = put o r)
      (rest : Aligned w is os) : Aligned w (i :: is) (o :: os)

theorem snoc {w : Word} {is : List Nat} {os : List (Op k p)} {i : Nat} {o : Op k p}
    (h : Aligned w is os) (suffix : ∃ r, w.drop i = put o r) :
    Aligned w (is ++ [i]) (os ++ [o]) := by
  induction h with
  | nil => exact .cons suffix .nil
  | cons h _ ih => exact .cons h ih

theorem reversed (u : Word) (ops : List (Op k p)) :
    Aligned (u ++ bits ops) (starts u.length ops).reverse ops.reverse := by
  induction ops generalizing u with
  | nil => exact .nil
  | cons o os ih =>
    rw [starts,List.reverse_cons,List.reverse_cons,
      show bits (o :: os) = put o (bits os) from rfl]
    apply snoc
    · rw [OpPositions.append,← List.append_assoc,← List.length_append]
      exact ih _
    · exact ⟨bits os,List.drop_left⟩

theorem program (x : GameInput) :
    Aligned (encodeGame x) (startsAt x).reverse (code x.formula).reverse := by
  have h := reversed (data x) (code x.formula)
  rw [show bits (code x.formula) = payload x from same_bits ..,← ProgramIndex.split] at h
  exact h

theorem nonempty (x : GameInput) : (startsAt x).reverse ≠ [] := by
  have e : ∀ f : InputFormula x.players.val x.atoms.val, code f ≠ [] := by
    intro f; cases f <;> simp [code]
  intro nil
  have h := (loaded x).1
  simp [nil,e] at h

end ATL.Complexity.LocatedOps
