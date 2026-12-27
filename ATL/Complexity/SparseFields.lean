import ATL.Complexity.SparseMasks

/-! Independent executable reader for sparse words. No padding,
rank assignment or reduction transducer is used in this reader. -/
namespace ATL.Complexity.Sparse.Reader
open Encoding SingleArena Block.Paper ATSFlagScan
variable {k : Nat}

def split : Word → Option (List Word)
  | [] => some []
  | false::w => (split w).map ([] :: ·)
  | [true] => none
  | true::b::w => do
    let x::xs ← split w | none
    return (b::x)::xs

theorem ok (xs : List Word) : split (packets xs) = some xs := by
  induction xs with
  | nil => rfl
  | cons u xs ih =>
    induction u with
    | nil => exact congrArg (Option.map ([] :: ·)) ih
    | cons b u h =>
      change split (true::b::packets (u::xs)) = _
      rw [split,h]; rfl

theorem sound (w : Word) (xs : List Word) (h : split w = some xs) : w = packets xs := by
  induction w using split.induct generalizing xs with
  | case1 => simp [split] at h; subst xs; rfl
  | case2 w ih =>
    rw [split,Option.map_eq_some_iff] at h
    obtain ⟨ys,e,rfl⟩ := h
    rw [ih _ e]
    rfl
  | case3 => contradiction
  | case4 b w ih =>
    cases e : split w with
    | none => rw [split,e] at h; contradiction
    | some ys =>
      rw [split,e] at h
      cases ys with
      | nil => contradiction
      | cons u ys =>
        change some ((b::u)::ys) = some xs at h
        cases h
        rw [ih _ e]; rfl

def group (k : Nat) (w : Word) : Option (Fin k → Prop) :=
  if h : w.length = k then some (InputFormula.members ⟨w.toArray,by simpa using h⟩) else none

theorem group_ok (C : Fin k → Prop) : group k (mask C).toList = some C := by
  simp [group,Vector.toList,members]

theorem group_sound {w : Word} {C : Fin k → Prop} (h : group k w = some C) :
    w = (mask C).toList := by
  unfold group at h
  split at h
  · rename_i e
    subst k
    cases h
    rw [mask_members]
    simp
  · contradiction

end ATL.Complexity.Sparse.Reader
