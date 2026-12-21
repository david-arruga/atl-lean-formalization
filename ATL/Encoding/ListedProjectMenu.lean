import ATL.Encoding.ListedProjectScan

namespace ATL.Encoding.Listed.Wire.Pull.Project
open Arithmetic

variable {q : Nat}
open Selection

def menuBits (xs : List (List (Fin q))) := putHeader xs.length [] ++ rest xs

theorem wire (m : Menu q) : menuBits m.val = (menu q).bits m := rfl

/-- Count the menu header, scan, and clearing the residual register. -/
def time (xs : List (List (Fin q))) (u : Word) :=
  xs.length + 1 + cost xs u + (u.length+1)

theorem project (xs : List (List (Fin q))) (w a r u o : Word) :
    Steps (.field,store q (menuBits xs ++ w) a r u o 0) (time xs u)
      ((if found xs u then .load else .rewind false),
       store q w (push (menuBits xs) a) r [] (output xs u o) 0) := by
  rw [menuBits,List.append_assoc,push_append,← putHeader_append,List.nil_append]
  have h := header (store q (rest xs ++ w) a r u o 0) xs.length 0
  rw [Nat.zero_add] at h
  obtain ⟨v,e,k⟩ := scan xs w (push (putHeader xs.length []) a) r u o
  have t := clear (store q w (push (rest xs) (push (putHeader xs.length []) a)) r []
    (output xs u o) 0) v (found xs u)
  rw [e] at t
  exact (h.join k).join t

theorem restore (q : Nat) (x w r o : Word) (b : Bool) :
    Steps (.rewind b,store q w (push x []) r [] o 0) (x.length+1)
      (.done b,store q (x++w) [] r [] o 0) := by
  have h := rewind (store q w [] r [] o 0) x.reverse w b
  rw [List.length_reverse,List.reverse_reverse] at h
  simp only [push,List.append_nil]
  exact h

/-- Entry with the binary countdown already supplied. The end test for
another action is executed only following successful selection. -/
def duration (xs : List (List (Fin q))) (u : Word) :=
  time xs u + (found xs u).toNat + ((menuBits xs).length+1)

theorem solo (xs : List (List (Fin q))) (w u o : Word) :
    Steps (.field,store q (menuBits xs ++ w) [] [] u o 0) (duration xs u)
      (.done (found xs u),store q (menuBits xs ++ w) [] [] [] (output xs u o) 0) := by
  have h := project xs w [] [] u o
  unfold duration
  refine Steps.join ?_ (restore q _ w [] _ _)
  cases e : found xs u <;> rw [e] at h
  · exact h
  · exact h.join (.more rfl (.refl _))

/-- The extra inspection on exhaustion has no associated borrow. -/
theorem inspections (xs : List (List (Fin q))) (u : Word) :
    (seek xs u).1.2 = (seek xs u).2.2 + (!found xs u).toNat := by
  rw [(limited xs u _ rfl).2,seek_eq]
  by_cases h : number u < xs.length
  · rw [pick_spec xs ⟨_,h⟩]
    simp [found,h,Nat.min_eq_right h]
  · have e := exhausted xs _ (Nat.le_of_not_gt h)
    rw [lookup_eq] at e
    rw [e]
    simp [found,h,Nat.min_eq_left (by omega : xs.length ≤ number u + 1)]

theorem output_eq (xs : List (List (Fin q))) (u o : Word) :
    output xs u o = if number u < xs.length then
      push (field (pick xs (number u)).1) o else o := by
  simp [output,found,seek_eq]

end ATL.Encoding.Listed.Wire.Pull.Project
