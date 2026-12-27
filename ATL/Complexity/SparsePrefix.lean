import ATL.Complexity.SparseDecoder

/-! No second tree, ignored suffix bit or partial field can follow
a complete source word. The result also applies to the target. -/
namespace ATL.Complexity.Sparse.Reader
open Encoding SingleArena Block.Paper
variable {k : Nat}

theorem concat (xs : List Word) (v : Word) :
    split (packets xs ++ v) = (split v).map (xs ++ ·) := by
  induction xs with
  | nil => simp [show packets [] = [] from rfl]
  | cons u xs ih =>
    induction u with
    | nil =>
      change split (false::(packets xs ++ v)) = _
      rw [split,ih]
      cases split v <;> rfl
    | cons b u h =>
      change split (true::b::(packets (u::xs) ++ v)) = _
      rw [split,h]
      cases split v <;> rfl

theorem suffix (xs ys : List Word) (fs : List (Tree k)) (h : stack (xs ++ ys) = some fs) :
    ∃ gs : List (Tree k), stack ys = some gs := by
  induction xs generalizing fs with
  | nil => exact ⟨_,h⟩
  | cons v xs ih =>
    rw [List.cons_append,stack,Option.bind_eq_some_iff] at h
    obtain ⟨_,a,_⟩ := h
    exact ih _ a

theorem prefixFree (f : Tree k) (v : Word) (g : Tree k)
    (h : inputWord f ++ v = inputWord g) : f = g ∧ v = [] := by
  have a := congrArg readHeader h
  rw [inputWord,inputWord,raw,raw,← putHeader_append,readHeader_putHeader,readHeader_putHeader] at a
  have b := (Prod.mk.inj (Option.some.inj a)).2
  have c := congrArg split b
  rw [concat,ok,Option.map_eq_some_iff] at c
  obtain ⟨xs,d,e⟩ := c
  have t := stack_ok g [] [] rfl
  rw [List.append_nil,← e] at t
  obtain ⟨fs,p⟩ := suffix _ _ _ t
  rw [stack_ok f _ _ p] at t
  obtain ⟨rfl,rfl⟩ := List.cons.inj (Option.some.inj t)
  rw [sound _ _ d,← stack_sound _ _ p]
  exact ⟨rfl,rfl⟩

theorem trailing (f : Tree k) (b : Bool) (v : Word) :
    read k (inputWord f ++ b::v) = none := by
  cases h : read k (inputWord f ++ b::v) with
  | none => rfl
  | some g =>
    have e := (prefixFree f _ g ((exact _ _).mp h)).2
    contradiction

end ATL.Complexity.Sparse.Reader
