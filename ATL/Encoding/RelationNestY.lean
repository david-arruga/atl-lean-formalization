import ATL.Encoding.RelationNestV

namespace ATL.Encoding.Listed.Relation.VM.Nest
open Forward Stack Script Framed
open Gather (push push_append values block)

def yLoop (rev : Bool) := Cmd.loop (fun h => h.right == some true)
  (doOp {idle with right := .pop,bits := .push true,usedAction := .push true} ⋄
    v rev ⋄ take .right)

def y (rev : Bool) := yLoop rev ⋄ close .y ⋄ rewind .right
def yStep (rev : Bool) (w : Nat) (xs ys : List Nat) := 1+(1+(vTime rev w xs ys+1))
def body (ys : List (List Nat)) := ys.flatMap block
def yBits (rev : Bool) (w : Nat) (ys : List (List Nat)) (xs : List Nat) :=
  foldBits false (vBits rev w xs) ys
def yTime (rev : Bool) (w : Nat) (ys : List (List Nat)) (xs : List Nat) :=
  eachTime (yStep rev w xs) ys + (6*ys.length+4+(2*(body ys).length+1))

variable (rev : Bool) (f : Keep) (l r : Word) (w : Nat) (xs : List Nat) (o : Word)

def yState (n : Nat) (a : Word) :=
  vState {f with ny := n} l r w xs o 0 a

theorem blockPush (ys : List Nat) (a : Word) :
    push (block ys) a = false::push (values ys) (true::a) := by
  simp [push,block,List.append_assoc]

theorem blockAppend (ys : List Nat) (a : Word) :
    block ys ++ a = true::(values ys ++ false::a) := by simp [block,List.append_assoc]

theorem yScan (ys : List (List Nat)) (n : Nat) (a : Word) :
    Runs (yLoop rev) (yState f l (body ys ++ false::r) w xs o n a)
      (yState f l (false::r) w xs (push (ys.flatMap (vBits rev w xs)) o)
        (n+ys.length) (push (body ys) a)) (eachTime (yStep rev w xs) ys) := by
  induction ys generalizing n a o with
  | nil => exact .stop rfl
  | cons zs ys ih =>
    let t := body ys ++ false::r
    let b := push (vBits rev w xs zs) o
    have g := vRun rev {f with ny := n+1} l t w xs o zs (true::a)
    have z := ih b (n+1) (false::push (values zs) (true::a))
    have p : body (zs::ys) = block zs ++ body ys := rfl
    rw [p,List.append_assoc,push_append,blockAppend,blockPush,List.flatMap_cons,push_append,
      List.length_cons,show n+(ys.length+1) = n+1+ys.length by omega,consTime,yStep]
    exact .more rfl (.seq (.act _ _) (.seq g (.act _ _))) z

theorem yRun (ys : List (List Nat)) :
    let a := fun out => yState f l (body ys ++ false::r) w xs out 0 []
    Runs (y rev) (a o) (a (push (yBits rev w ys xs) o)) (yTime rev w ys xs) := by
  let b := push (ys.flatMap (vBits rev w xs)) o
  have g := yScan rev f l r w xs o ys 0 []
  have h := closeAll {(current f) with nv := 0,ys := (body ys).reverse} (sourceRow xs l)
    (false::r) w b .y ys.length
  have z := restore .right {(current f) with nv := 0,ny := 0} (false::r) (sourceRow xs l) w
    (push (ending false ys.length) b) (body ys).reverse
  rw [Nat.zero_add,show push (body ys) [] = (body ys).reverse by simp [push]] at g
  rw [show push (body ys).reverse (false::r) = body ys ++ false::r by simp [push],
    List.length_reverse] at z
  rw [yBits,foldBits,push_append]
  exact .seq g (.seq h z)

end ATL.Encoding.Listed.Relation.VM.Nest
