import ATL.Encoding.ListedProjectCompare

namespace ATL.Encoding.Listed.Wire.Pull.Project.Resolve
open Forward Stack
variable {k p q : Nat}

def contains (u : Word) (xs : List (Fin q)) := xs.any fun x => decide (code x=u)

theorem payload (xs : List (Fin q)) (u w a o : Word) (i j : Nat) (g : Flags)
    (b v : Bool) (h : u.length = indexWidth q) :
    let x := xs.flatMap (Field.dest q).bits
    drive (xs.length*(2*indexWidth q+3)+1)
      (st (.item b v) g (data (x ++ w) a u o i j xs.length)) =
    st (.player (b && (v || contains u xs))) g (data w (push x a) u o i j 0) := by
  dsimp only
  induction xs generalizing a v with
  | nil => rw [List.length_nil,Nat.zero_mul]; cases v <;> rfl
  | cons t xs ih =>
    rw [List.flatMap_cons,List.append_assoc,push_append,List.length_cons,Nat.succ_mul,
      Nat.add_comm (xs.length*_ ),Nat.add_assoc]
    have e : contains u (t::xs) = (decide (code t=u) || contains u xs) := by
      simp [contains]
    rw [e,← Bool.or_assoc]
    exact join (one t u (xs.flatMap (Field.dest q).bits ++ w) a o i j xs.length g b v h)
      (ih _ _)

theorem header (d n i j : Nat) (w a u o : Word) (g : Flags) (b : Bool) :
    drive (d+1) (st (.size b) g (data (putHeader d w) a u o i j n)) =
      st (.item b false) g (data w (push (putHeader d []) a) u o i j (n+d)) := by
  induction d generalizing a n with
  | zero => rfl
  | succ d ih =>
    rw [show putHeader d.succ [] = [true] ++ putHeader d [] from rfl,
      push_append,show n+d.succ = n.succ+d by omega]
    apply more
    exact ih (n+1) (true::a)

theorem proposal (xs : List (Fin q)) (u w a o : Word) (i j : Nat) (g : Flags)
    (b : Bool) (h : u.length = indexWidth q) :
    drive (fieldTime xs+1)
      (st (.player b) g (data (field xs ++ w) a u o (i+1) j 0)) =
    st (.player (b && contains u xs)) g (data w (push (field xs) a) u o i (j+1) 0) := by
  rw [show field xs = putHeader xs.length [] ++ xs.flatMap (Field.dest q).bits from rfl,
    List.append_assoc,push_append,← putHeader_append,List.nil_append]
  have e := header xs.length 0 i (j+1) (xs.flatMap (Field.dest q).bits ++ w) a u o g b
  rw [Nat.zero_add] at e
  have t := payload xs u w (push (putHeader xs.length []) a) o i (j+1) g b false h
  rw [Bool.false_or] at t
  apply more
  exact join e t

def common (xs : List (List (Fin q))) (u : Word) := xs.all (contains u)

theorem group (xs : List (List (Fin q))) (u w a o : Word) (j : Nat) (g : Flags)
    (b : Bool) (h : u.length = indexWidth q) :
    drive (traverse xs + 1)
      (st (.player b) g (data (rest xs ++ w) a u o xs.length j 0)) =
    st (.reset (b && common xs u)) g (data w (push (rest xs) a) u o 0 (j+xs.length) 0) := by
  induction xs generalizing j a b with
  | nil => cases b <;> rfl
  | cons x xs ih =>
    rw [show rest (x::xs) = field x ++ rest xs from rfl,List.append_assoc,push_append,
      show traverse (x::xs) = fieldTime x + 1 + traverse xs from rfl,Nat.add_assoc,
      show common (x::xs) u = (contains u x && common xs u) from rfl,← Bool.and_assoc,
      List.length_cons,show j+xs.length.succ = j.succ+xs.length by omega]
    exact join (proposal x u (rest xs ++ w) a o xs.length j g b h) (ih _ _ _)

end ATL.Encoding.Listed.Wire.Pull.Project.Resolve
