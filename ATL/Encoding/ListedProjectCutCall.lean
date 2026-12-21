import ATL.Encoding.ListedProjectPoint

namespace ATL.Encoding.Listed.Wire.Pull.Project.Model
open Forward Stack
variable {k p q : Nat}

open RowMachine (Deck)

def scratch (s : Deck Word) (k i j : Nat) : Deck Word :=
  {s with address := marks k,core := {s.core with spent := marks i,size := marks j}}

theorem count (s : Deck Word) (k i : Nat) :
    run (k+1) (.count,scratch s k i i) = (.reset,scratch s 0 (i+k) (i+k)) := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    rw [show i+k.succ = i.succ+k by omega]
    apply more
    exact ih (i+1)

theorem reset (s : Deck Word) (k i j : Nat) :
    run (i+1) (.reset,scratch s k i j) = (.cut (.fetch .load),scratch s (k+i) 0 j) := by
  induction i generalizing k with
  | zero => rfl
  | succ i ih =>
    rw [show k+i.succ = k.succ+i by omega]
    apply more
    exact ih (k+1)

def stage (s : Deck Word) (x l a h : Word) : Deck Word :=
  {s with core := {s.core with menu := x,left := l,right := a,pending := h}}

def pair (r : Row k p q) (w o : Word) (n : Nat) :=
  stage (work w o k p n (indexWidth q)) [] (push (Batch.menus r) [])
    (push (MenuControl.input r.menus) []) []

def cutTime (r : Row k p q) := k+1+(k+1)+Cut.time r+1

theorem cut (r : Row k p q) (w o : Word) (n : Nat) :
    run (cutTime r) (.count,work (Batch.menus r ++ w) o k p n (indexWidth q)) =
      (.menus,pair r w o n) := by
  let s := work (Batch.menus r ++ w) o k p n (indexWidth q)
  have a := count s k 0
  have b := reset s 0 k k
  rw [Nat.zero_add] at a b
  have h := segment Cut.prog _ (cutStep (work [] o k p n 0)) (Cut.first r w)
  exact join (join (join a b) h) (t := 1) rfl

theorem menus (s : Deck Word) (a x h : Word) :
    run (a.length+1) (.menus,stage s x a h []) =
      (.arities,stage s (push a x) [] h []) := by
  induction a generalizing x with
  | nil => rfl
  | cons b a ih =>
    rw [show b::a = [b]++a from rfl,push_append]
    apply more
    exact ih (b::x)

theorem arities (s : Deck Word) (m a x : Word) :
    run (a.length+1) (.arities,stage s m [] a x) =
      (.write,stage s m [] [] (push a x)) := by
  induction a generalizing x with
  | nil => rfl
  | cons b a ih =>
    rw [show b::a = [b]++a from rfl,push_append]
    apply more
    exact ih (b::x)

end ATL.Encoding.Listed.Wire.Pull.Project.Model
