import ATL.Encoding.RelationSweep

namespace ATL.Encoding.Listed.Relation.VM.Sweep
open Forward Physical RelationCheck
open Gather (push push_append)
open Cursor (pos)
variable {q r p : Nat}

def numbered (n : Nat) (is : List (Fin q)) := is.map Fin.val = List.range' n is.length

theorem order (q : Nat) : numbered 0 (List.finRange q) := by
  apply List.ext_getElem
  · simp
  intro i h g
  simp

theorem head (n : Nat) (i : Fin q) (is : List (Fin q)) (ok : numbered n (i::is)) :
    i.val = n ∧ numbered (n+1) is := by
  simpa only [numbered,List.map_cons,List.length_cons,List.range'_succ,List.cons.injEq] using ok

def fields (X : Table q p) (is : List (Fin q)) := is.flatMap fun i => Rows.record (X.menu i)

theorem present (xs : Menu (Fin q)) (l : Word) :
    (Physical.scan (place (Rows.record xs ++ l))).isSome = true := by
  rw [Physical.top]
  have h : Rows.record xs ≠ [] := by simp [Rows.record,Gather.encoded]
  cases e : Rows.record xs <;> first | contradiction | rfl

variable (back : Bool) (X : Table q p) (Y : Table r p) (i : Fin q)

def cost (j : Fin r) :=
  Cell.ticks back X Y (i,j)+1+(Cursor.moveTime (Y.menu j)+1)+1

def colTime (js : List (Fin r)) := (js.map (cost back X Y i)).sum + 1
def written (js : List (Fin r)) := js.flatMap fun j => Cell.instruction back X Y (i,j)

def width (r : Nat) := place (AddressWriter.ones r)

def cursor (l a : Word) := pos (Rows.record (X.menu i) ++ l) a i.val

theorem cols (js : List (Fin r)) (l a b o : Word) (n : Nat) (ok : numbered n js)
    {t : Nat} {s : State back}
    (tail : (machine back).First (.resetY (cursor X i l a) (width r)
      (place (push (written back X Y i js) o))
      (Cursor.launch Cursor.rewind (pos [] (push (fields Y js) b) (n+js.length)))) t s) :
    (machine back).First (.col (cursor X i l a) (pos (fields Y js) b n) (width r) (place o))
      (colTime back X Y i js+t) s := by
  induction js generalizing n b o with
  | nil =>
    rw [show colTime back X Y i []+t = t+1 by simp [colTime,Nat.add_comm]]
    exact next rfl tail
  | cons j js ih =>
    obtain ⟨rfl,e⟩ := head n j js ok
    let out := push (Cell.instruction back X Y (i,j)) o
    let log := push (Rows.record (Y.menu j)) b
    rw [written,List.flatMap_cons,push_append,fields,List.flatMap_cons,push_append,
      List.length_cons,show j.val+(js.length+1) = j.val+1+js.length by omega] at tail
    have z := ih log out (j.val+1) e tail
    have g := Cursor.next (fields Y js) b j.val (Y.menu j)
    have h := g.thenRun (machine back) (State.right (cursor X i l a) (width r) (place out))
      (rightLink _ _ _) (fun _ => rfl) z
    have v := Cell.first back X Y (i,j) l (fields Y js) o
    have done : Cell.stopped (Cell.finish back X Y (i,j) l (fields Y js) out) = true := v.stop
    have u : (machine back).tick (.write (place a) (place b)
        (Cell.finish back X Y (i,j) l (fields Y js) out)) =
        .right (cursor X i l a) (width r) (place out)
          (Cursor.launch Cursor.move (pos (Rows.record (Y.menu j) ++ fields Y js) b j.val)) := by
      simp only [machine,tick,done,if_true]
      rfl
    rw [← u] at h
    have w := v.thenRun (machine back) (State.write (place a) (place b)) (writeLink _ _)
      (fun _ => rfl) h
    rw [show colTime back X Y i (j::js)+t =
      Cell.ticks back X Y (i,j)+1+(Cursor.moveTime (Y.menu j)+1+(colTime back X Y i js+t))+1 by
        rw [colTime,List.map_cons,List.sum_cons,cost,colTime]; omega]
    apply next rfl
    change (machine back).First (tick (.col _ (pos (Rows.record (Y.menu j) ++ fields Y js) b j.val)
      (width r) (place o))) _ _
    rw [tick]
    simp only [pos,present,if_true]
    exact w

end ATL.Encoding.Listed.Relation.VM.Sweep
