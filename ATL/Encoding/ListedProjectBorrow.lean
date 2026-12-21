import ATL.Encoding.ListedProjectControl

namespace ATL.Encoding.Listed.Wire.Pull.Project
open Arithmetic

/-- Only digits traversed by the borrow are transferred to low.
The turn costs one transition whether the borrow succeeds or fails. -/
theorem subtract (s : Store) (u l : Word) :
    Steps (.borrow,{s with digits := u,low := l})
      (2*(predDigits u).2.2+1)
      (.back (predDigits u).2.1,{s with digits := (predDigits u).1,low := l}) := by
  induction u generalizing l with
  | nil => exact .more rfl (.refl _)
  | cons b u ih =>
    cases b with
    | true => exact .more rfl (.more rfl (.more rfl (.refl _)))
    | false =>
      simp only [predDigits,Nat.mul_succ]
      have h := ih (true::l)
      exact .more rfl (h.join (.more rfl (.refl _)))

theorem countdown (s : Store) (u : Word) :
    let b := (predDigits u).2.1
    Steps (.borrow,{s with digits := u,low := []})
      (2*(predDigits u).2.2+2)
      (.size b b,{s with digits := (predDigits u).1,low := []}) :=
  (subtract s u []).join (.more rfl (.refl _))

theorem clear (s : Store) (u : Word) (f : Bool) :
    Steps (.clear f,{s with digits := u}) (u.length+1)
      ((if f then .load else .rewind false),{s with digits := []}) := by
  induction u with
  | nil => exact .more rfl (.refl _)
  | cons b u ih => exact .more rfl ih

theorem rewind (s : Store) (a w : Word) (ok : Bool) :
    Steps (.rewind ok,{s with src := w,archive := a}) (a.length+1)
      (.done ok,{s with src := a.reverse ++ w,archive := []}) := by
  induction a generalizing w with
  | nil => exact .more rfl (.refl _)
  | cons b a ih =>
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact .more rfl (ih (b::w))

/-- The caller supplies high digits first. Loading reverses them once. -/
def pack (w : Word) := w.flatMap (fun b => [true,b]) ++ [false]

theorem load (s : Store) (w r u : Word) :
    Steps (.load,{s with actions := pack w ++ r,digits := u}) (2*w.length+1)
      (.field,{s with actions := r,digits := w.reverse ++ u}) := by
  induction w generalizing u with
  | nil => exact .more rfl (.refl _)
  | cons b w ih =>
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,Nat.mul_succ]
    exact .more rfl (.more rfl (ih (b::u)))

end ATL.Encoding.Listed.Wire.Pull.Project
