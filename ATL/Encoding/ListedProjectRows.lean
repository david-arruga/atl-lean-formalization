import ATL.Encoding.ListedProjectConnect

namespace ATL.Encoding.Listed.Wire.Pull.Project.Model
open Forward Stack
variable {k p q : Nat}

def rowTime (r : Row k p q) :=
  (p+1+(p+1)) + cutTime r + denseTime r + transferTime r + (Resolve.time r+1) + 1

theorem single (r : Row k p q) (hk : 0 < k) (hp : 0 < p) (ok : r.Valid)
    (w o : Word) (n : Nat) :
    run (rowTime r) (.loop,work ((Wire.row k p q hp).bits r ++ w) o k p (n+1) (indexWidth q)) =
      (.loop,work w (push r.run.bits o) k p n (indexWidth q)) := by
  let d := indexWidth q
  let x := push r.labels.toList o
  let y := push (MenuControl.input r.menus) x
  have a := labels r.labels.toList (Batch.menus r ++ w) o k n d 0
  have b := back k n d 0 p (Batch.menus r ++ w) x
  rw [Vector.length_toList,Nat.zero_add] at a
  rw [Nat.zero_add] at b
  have c := cut r w x n
  have f := dense r w x n
  have g := transfer r w y n
  have h := resolve r hk ok w y n
  rw [native,List.append_assoc,Row.run,push_append,push_append]
  apply more
  exact join (join (join (join (join a b) c) f) g) h

def raw (x : Source) (ss : List (Fin x.states.val)) :=
  ss.flatMap fun i => (Wire.row x.players.val x.atoms.val x.states.val x.atoms.property).bits (x.rows i)

def translated (x : Source) (ss : List (Fin x.states.val)) :=
  ss.flatMap fun i => (x.rows i).run.bits

def elapsed (x : Source) (ss : List (Fin x.states.val)) :=
  (ss.map fun i => rowTime (x.rows i)).sum

theorem rows (x : Source) (ok : x.Valid) (ss : List (Fin x.states.val)) (w o : Word) :
    let k := x.players.val
    let p := x.atoms.val
    let d := indexWidth x.states.val
    run (elapsed x ss) (.loop,work (raw x ss ++ w) o k p ss.length d) =
      (.loop,work w (push (translated x ss) o) k p 0 d) := by
  dsimp only
  induction ss generalizing o with
  | nil => rfl
  | cons i ss ih =>
    rw [raw,List.flatMap_cons,List.append_assoc,translated,List.flatMap_cons,push_append]
    exact join (single (x.rows i) x.players.property x.atoms.property (ok i) (raw x ss ++ w)
      o ss.length) (ih _)

theorem target (x : Source) (ok : x.Valid) (ss : List (Fin x.states.val)) :
    translated x ss = ss.flatMap (fun i => (x.target.rows i).bits) := by
  unfold translated
  have h : (fun i => (x.rows i).run.bits) = (fun i => (x.target.rows i).bits) :=
    funext fun i => (x.rows i).run_bits (ok i) i
  exact congrArg (fun f => ss.flatMap f) h

end ATL.Encoding.Listed.Wire.Pull.Project.Model
