import ATL.Encoding.ListedProjectExpandSend

namespace ATL.Encoding.Listed.Wire.Pull.Project.Expand
open Forward Stack
variable {k p q : Nat}
open Engine (Deck waitOp)
open Feed (idleAux)

def rowBits (r : Row k p q) := r.labels.toList ++ Batch.menus r

def scanTime (r : Row k p q) :=
  p+1+(p+1)+Model.cutTime r+((Batch.menus r).length+1)+(p+1)+
    ((MenuControl.input r.menus).length+1)+((rowBits r).length+1)

def deck (k p q : Nat) (a : Feed.Aux Word) (w v l o : Word) : Deck Word :=
  ⟨{inbox a [] l o with agents := v,used := []},Model.work w [] k p 0 (indexWidth q)⟩

theorem scan (r : Row k p q) (f : Bool) (a : Feed.Aux Word) (w v l o : Word) :
    run (scanTime r) (.labels f,deck k p q a (rowBits r ++ w) v l o) =
      (if f then .erase else .borrow true,
        deck k p q a w v (push (rowBits r) l) (Resolve.write (rowBits r) o f)) := by
  let d := indexWidth q
  let u := (deck k p q a w v l o).aux
  let m := Batch.menus r
  let x := r.labels.toList
  let z := push (MenuControl.input r.menus) []
  let s := Model.work w [] k p 0 d
  have t := labels u f x (m++w) [] k 0 d 0
  have g := refillLabels u f k 0 d 0 p (m++w) (push x [])
  have h := cut u f r w (push x []) 0
  have j := menus u s f (push m []) z (push x []) []
  have b := labelBits u s f z (push x []) m
  have c := clear u s f (push (MenuControl.input r.menus) []) (rowBits r)
  have e : x.length = p := Vector.length_toList
  rw [e,Nat.zero_add] at t
  rw [Nat.zero_add] at g
  rw [Model.length,Model.inverse] at j
  rw [Model.length,e,show push (push x []) m = x ++ m by simp [push]] at b
  rw [Model.length] at c
  rw [show rowBits r = x ++ m from rfl,List.append_assoc]
  exact join (join (join (join (join (join t g) h) j) b) c) (send u s f (rowBits r) l o)

theorem scan_le (r : Row k p q) : scanTime r ≤ 20*(rowBits r).length+12 := by
  have h := Prep.subtotal r (List.finRange k)
  rw [Prep.exactInput] at h
  have a := Pipe.scale r
  unfold scanTime Model.cutTime Cut.time rowBits
  rw [List.length_append,Vector.length_toList]
  unfold Batch.menus at *
  omega

end ATL.Encoding.Listed.Wire.Pull.Project.Expand
