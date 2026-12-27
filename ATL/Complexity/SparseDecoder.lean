import ATL.Complexity.SparseParser

/-! The two languages can also be stated by running a decoder,
independent of the stack realizability arguments. -/
namespace ATL.Complexity.Sparse.Reader
open Encoding SingleArena Block.Paper
variable {k : Nat}

def read (k : Nat) (w : Word) : Option (Tree k) := do
  let (r,v) ← readHeader w
  if r ≠ k then none else
    let xs ← split v
    let [f] ← stack xs | none
    return f

theorem ok_tree (f : Tree k) : read k (inputWord f) = some f := by
  have t := stack_ok f [] [] rfl
  rw [List.append_nil] at t
  simp [read,inputWord,raw,readHeader_putHeader,ok,t]

theorem exact (w : Word) (f : Tree k) : read k w = some f ↔ w = inputWord f := by
  refine ⟨?_,fun e => e.symm ▸ ok_tree f⟩
  intro h
  cases a : readHeader w with
  | none => simp [read,a] at h
  | some p =>
    obtain ⟨r,v⟩ := p
    by_cases b : r = k
    · subst r
      cases c : split v with
      | none => simp [read,a,c] at h
      | some xs =>
        cases d : stack (k:=k) xs with
        | none => simp [read,a,c,d] at h
        | some fs =>
          have e : fs = [f] := by
            match fs with
            | [] => simp [read,a,c,d] at h
            | [_] => simp [read,a,c,d] at h; rw [h]
            | _::_::_ => simp [read,a,c,d] at h
          subst fs
          have t := stack_sound _ _ d
          simp [forest] at t
          rw [(readHeader_iff ..).mp a,sound v xs c,← t]
          rfl
    · simp [read,a,b] at h

theorem all (pos : 0 < k) (w : Word) :
    language pos w ↔ ∃ f, read k w = some f ∧ Satisfiable pos f := by
  simp only [language,exact]

theorem one (s : Bool) (pos : 0 < k) (w : Word) :
    single s pos w ↔ ∃ f, read k w = some f ∧ oneName s f ∧ Satisfiable pos f := by
  simp only [single,exact]

theorem player (pos : 0 < k) (f : Tree k) :
    read k (translate (inputWord f)) = some (target f) := by
  rw [exact,translate_tree pos]

end ATL.Complexity.Sparse.Reader
