import ATL.Encoding.RelationSweepCol

namespace ATL.Encoding.Listed.Relation.VM.Sweep
open Forward Physical RelationCheck
open Gather (push push_append)
open Cursor (pos)
variable {q r p : Nat}

def table (X : Table q p) := pos (Rows.menus X) [] 0
def resetCost (X : Table q p) := Cursor.resetTime (Rows.menus X).reverse q

variable (back : Bool) (X : Table q p) (Y : Table r p)

def rowCost (i : Fin q) :=
  colTime back X Y i (List.finRange r) + (resetCost Y+1+(Cursor.moveTime (X.menu i)+1)) + 1

def rowTime (is : List (Fin q)) := (is.map (rowCost back X Y)).sum+1
def payload (is : List (Fin q)) := is.flatMap fun i => written back X Y i (List.finRange r)

theorem rows (is : List (Fin q)) (a o : Word) (n : Nat) (ok : numbered n is)
    {t : Nat} {s : State back}
    (tail : (machine back).First (.resetX (table Y) (width r)
      (place (push (payload back X Y is) o))
      (Cursor.launch Cursor.rewind (pos [] (push (fields X is) a) (n+is.length)))) t s) :
    (machine back).First (.row (pos (fields X is) a n) (table Y) (width r) (place o))
      (rowTime back X Y is+t) s := by
  induction is generalizing n a o with
  | nil =>
    rw [show rowTime back X Y []+t = t+1 by simp [rowTime,Nat.add_comm]]
    exact next rfl tail
  | cons i is ih =>
    obtain ⟨rfl,e⟩ := head n i is ok
    let out := push (written back X Y i (List.finRange r)) o
    let log := push (Rows.record (X.menu i)) a
    rw [payload,List.flatMap_cons,push_append,fields,List.flatMap_cons,push_append,
      List.length_cons,show i.val+(is.length+1) = i.val+1+is.length by omega] at tail
    have z := ih log out (i.val+1) e tail
    have g := Cursor.next (fields X is) a i.val (X.menu i)
    have h := g.thenRun (machine back) (State.left (table Y) (width r) (place out))
      (leftLink _ _ _) (fun _ => rfl) z
    have u := Cursor.reset [] (Rows.menus Y).reverse r
    rw [show push (Rows.menus Y).reverse [] = Rows.menus Y by simp [Gather.push]] at u
    have b := u.thenRun (machine back)
      (State.resetY (cursor X i (fields X is) a) (width r) (place out))
      (resetYLink _ _ _) (fun _ => rfl) h
    have c := cols back X Y i (List.finRange r) (fields X is) a [] o 0 (order r)
      (s := s) (t := resetCost Y+1+(Cursor.moveTime (X.menu i)+1+(rowTime back X Y is+t)))
    rw [List.length_finRange,Nat.zero_add,show push (fields Y (List.finRange r)) [] =
      (Rows.menus Y).reverse by simp [Gather.push]; rfl] at c
    have w := c b
    rw [show rowTime back X Y (i::is)+t =
      colTime back X Y i (List.finRange r) + (resetCost Y+1+
        (Cursor.moveTime (X.menu i)+1+(rowTime back X Y is+t)))+1 by
      rw [rowTime,List.map_cons,List.sum_cons,rowCost,rowTime]; omega]
    apply next rfl
    change (machine back).First (tick (.row (pos (Rows.record (X.menu i) ++ fields X is) a i.val)
      (table Y) (width r) (place o))) _ _
    rw [tick]
    simp only [pos,present,if_true]
    exact w

end ATL.Encoding.Listed.Relation.VM.Sweep
