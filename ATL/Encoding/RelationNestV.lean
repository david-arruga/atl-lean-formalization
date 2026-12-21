import ATL.Encoding.RelationNestU

/-! Each target reply calls the full inner loop before being moved
to the log for the target menu. -/
namespace ATL.Encoding.Listed.Relation.VM.Nest
open Forward Stack Script Framed
open Gather (push push_append values)

def vLoop (rev : Bool) := Cmd.loop (fun h => h.right == some true)
  (doOp {idle with right := .pop,bits := .push true,size := .push true} ⋄
    u rev ⋄ field .right)

def v (rev : Bool) := vLoop rev ⋄ close .v
def vStep (rev : Bool) (w : Nat) (xs : List Nat) (j : Nat) :=
  1+(1+(uTime rev w xs j+(2*j+1+1)))
def vBits (rev : Bool) (w : Nat) (xs ys : List Nat) := foldBits true (uBits rev w xs) ys
def vTime (rev : Bool) (w : Nat) (xs ys : List Nat) :=
  eachTime (vStep rev w xs) ys + (6*ys.length+4)

def current (f : Keep) := {f with nu := 0,tmp := []}
def sourceRow (xs : List Nat) (l : Word) := values xs ++ false::l

variable (rev : Bool) (f : Keep) (l r : Word) (w : Nat) (xs : List Nat) (o : Word)

def vState (n : Nat) (a : Word) :=
  Framed.ready {(current f) with nv := n,ys := a} (sourceRow xs l) r w o

theorem vScan (ys : List Nat) (n : Nat) (a : Word) :
    Runs (vLoop rev) (vState f l (values ys ++ false::r) w xs o n a)
      (vState f l (false::r) w xs (push (ys.flatMap (uBits rev w xs)) o)
        (n+ys.length) (push (values ys) a)) (eachTime (vStep rev w xs) ys) := by
  induction ys generalizing n a o with
  | nil => exact .stop rfl
  | cons j ys ih =>
    let t := values ys ++ false::r
    let b := push (uBits rev w xs j) o
    let h := push (putHeader j []) (true::a)
    have g := uRun rev {f with nv := n+1,ys := true::a} l t w j o xs
    have e := skip .right {(current f) with nv := n+1} (true::a) t (sourceRow xs l) w b j
    have z := ih b (n+1) h
    have p : values (j::ys) = Gather.answer j ++ values ys := rfl
    rw [p,List.append_assoc,push_append,Gather.answer,List.cons_append,← putHeader_append,
      List.nil_append,List.flatMap_cons,push_append,List.length_cons,
      show n+(ys.length+1) = n+1+ys.length by omega,consTime,vStep]
    have m : push (true::putHeader j []) a = h := by simp [h,push,List.append_assoc]
    rw [m]
    exact .more rfl (.seq (.act _ _) (.seq g e)) z

theorem vRun (ys : List Nat) (a : Word) :
    Runs (v rev) (vState f l (values ys ++ false::r) w xs o 0 a)
      (vState f l (false::r) w xs (push (vBits rev w xs ys) o) 0 (push (values ys) a))
      (vTime rev w xs ys) := by
  have g := vScan rev f l r w xs o ys 0 a
  rw [Nat.zero_add] at g
  have h := closeAll {(current f) with ys := push (values ys) a} (sourceRow xs l) (false::r)
    w (push (ys.flatMap (uBits rev w xs)) o) .v ys.length
  rw [vBits,foldBits,push_append]
  exact .seq g h

end ATL.Encoding.Listed.Relation.VM.Nest
