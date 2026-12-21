import ATL.Encoding.ArrivalLayerStep

/-! The machine reads the same menus as the preceding menu writer.
Its result agrees in order and content with the canonical generator. -/
namespace ATL.Encoding.Listed.Forward.Layer
open Stack MenuControl
variable {k : Nat}

theorem flip (s r : Word) :
    Local.run prog (s.length+1) ⟨.flip,{ uniform [] with pending := s, menu := r }⟩ =
      st .next (push s r) [] [false] [] 0 0 0 := by
  induction s generalizing r with
  | nil => rfl
  | cons b s ih =>
    rw [List.length_cons,Local.run]
    change Local.run prog (s.length+1) ⟨.flip,{ uniform [] with pending := s, menu := b::r }⟩ = _
    rw [ih]
    simp [push,List.append_assoc]

theorem reverse_marks (n : Nat) : (unary n).reverse = unary n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [unary,List.reverse_cons,ih]
    exact (unary_append n 1).symm

theorem reversed (d : Menus (k+1)) :
    (input d).reverse = (input (tailMenus d)).reverse ++ false::unary (d 0).val := by
  rw [input_step,header,List.reverse_append,List.reverse_cons,reverse_marks,List.append_assoc]
  rfl

def duration : {k : Nat} → Menus k → Nat
  | 0,_ => 0
  | _+1,d =>
    duration (tailMenus d) + cost (Generate.produce (tailMenus d)).words (d 0).val

theorem product (d : Menus k) (s : Word) (h : s.head? ≠ some true) :
    Local.run prog (duration d) (st .next ((input d).reverse ++ s) [] [false] [] 0 0 0) =
      st .next s [] (stream (Generate.produce d).words) [] 0 0 0 := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    rw [duration,reversed,List.append_assoc,Local.add,List.cons_append,ih (tailMenus d) (false::_) (by simp),
      layer _ _ _ h]
    simp only [Generate.produce,block,Nat.zero_add]

def time (d : Menus k) := ((input d).length+1) + duration d + 1

def done (ps : List Word) := st .done [] [] (stream ps) [] 0 0 0

theorem generated (d : Menus k) :
    Local.run prog (time d) (boot (input d)) = done (ActionBits.store d) := by
  have f : Local.run prog ((input d).length+1) (boot (input d)) =
      st .next (push (input d) []) [] [false] [] 0 0 0 := flip _ _
  rw [time,Local.add,Local.add,f,push,product _ _ (by simp),Generate.words]
  rfl

end ATL.Encoding.Listed.Forward.Layer
