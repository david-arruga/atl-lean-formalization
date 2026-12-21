import ATL.Encoding.RelationNestAdvance

namespace ATL.Encoding.Listed.Relation.VM.Nest
open Forward Stack Script Framed
open Gather (push push_append values block)

def xLoop (rev : Bool) := Cmd.loop (fun h => h.left == some true)
  (doOp {idle with left := .pop,menu := .push true,usedPlayer := .push true} ⋄
    y rev ⋄ advance)

def writer (rev : Bool) := xLoop rev ⋄ close .x ⋄ rewind .left

def xStep (rev : Bool) (w : Nat) (ys : List (List Nat)) (xs : List Nat) :=
  1+(1+(yTime rev w ys xs+advanceTime xs))
def bits (rev : Bool) (w : Nat) (xs ys : List (List Nat)) :=
  foldBits true (yBits rev w ys) xs
def time (rev : Bool) (w : Nat) (xs ys : List (List Nat)) :=
  eachTime (xStep rev w ys) xs + (6*xs.length+4+(2*(body xs).length+1))

variable (rev : Bool) (l r : Word) (w : Nat) (ys : List (List Nat)) (o : Word)

def xState (n : Nat) (a : Word) :=
  Framed.ready {nx := n,xs := a} l (body ys ++ false::r) w o

theorem xScan (xs : List (List Nat)) (n : Nat) (a : Word) :
    Runs (xLoop rev) (xState (body xs ++ false::l) r w ys o n a)
      (xState (false::l) r w ys (push (xs.flatMap (yBits rev w ys)) o)
        (n+xs.length) (push (body xs) a)) (eachTime (xStep rev w ys) xs) := by
  induction xs generalizing n a o with
  | nil => exact .stop rfl
  | cons zs xs ih =>
    let t := body xs ++ false::l
    let b := push (yBits rev w ys zs) o
    have g := yRun rev {nx := n+1,xs := true::a} t r w zs o ys
    have e := advanceRun {nx := n+1} t (body ys ++ false::r) w b zs (true::a)
    have z := ih b (n+1) (false::push (values zs) (true::a))
    have p : body (zs::xs) = block zs ++ body xs := rfl
    rw [p,List.append_assoc,push_append,blockAppend,blockPush,List.flatMap_cons,push_append,
      List.length_cons,show n+(xs.length+1) = n+1+xs.length by omega,consTime,xStep]
    exact .more rfl (.seq (.act _ _) (.seq g e)) z

theorem xRun (xs : List (List Nat)) :
    let a := fun out => xState (body xs ++ false::l) r w ys out 0 []
    Runs (writer rev) (a o) (a (push (bits rev w xs ys) o)) (time rev w xs ys) := by
  let b := push (xs.flatMap (yBits rev w ys)) o
  have g := xScan rev l r w ys o xs 0 []
  have h := closeAll {xs := (body xs).reverse} (false::l) (body ys ++ false::r) w b .x xs.length
  have z := Nest.restore .left {} (false::l) (body ys ++ false::r) w
    (push (ending true xs.length) b) (body xs).reverse
  rw [Nat.zero_add,show push (body xs) [] = (body xs).reverse by simp [push]] at g
  rw [show push (body xs).reverse (false::l) = body xs ++ false::l by simp [push],
    List.length_reverse] at z
  rw [bits,foldBits,push_append]
  exact .seq g (.seq h z)

end ATL.Encoding.Listed.Relation.VM.Nest
