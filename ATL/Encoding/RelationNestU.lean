import ATL.Encoding.RelationNestMove

/-! For a fixed target reply j, enumerate every source reply i.
The inner prefix is rewound before the next j. -/
namespace ATL.Encoding.Listed.Relation.VM.Nest
open Forward Stack Script Framed
open Gather (push push_append values)

def eachTime {α : Type} (f : α → Nat) (xs : List α) := (xs.map f).sum + 1

theorem consTime {α : Type} (f : α → Nat) (x : α) (xs : List α) :
    eachTime f (x::xs) = f x + eachTime f xs := by
  rw [eachTime,List.map_cons,List.sum_cons,Nat.add_assoc]; rfl

def uLoop (rev : Bool) := Cmd.loop (fun h => h.left == some true)
  (doOp {idle with left := .pop,pending := .push true,dst := .push true} ⋄
    Framed.lookup rev ⋄ field .inner)

def u (rev : Bool) := uLoop rev ⋄ close .u ⋄ rewind .inner

def readAt (rev : Bool) (w j i : Nat) := addrBits rev w i j
def uStep (rev : Bool) (w j i : Nat) := 1+(1+(Framed.ticks rev w i j+(2*i+1+1)))
def uBits (rev : Bool) (w : Nat) (xs : List Nat) (j : Nat) :=
  foldBits false (readAt rev w j) xs
def uTime (rev : Bool) (w : Nat) (xs : List Nat) (j : Nat) :=
  eachTime (uStep rev w j) xs + (6*xs.length+4+(2*(values xs).length+1))

variable (rev : Bool) (f : Keep) (l r : Word) (w j : Nat) (o : Word)

def uState (n : Nat) (a : Word) :=
  Framed.ready {f with nu := n,tmp := a} l (putHeader j r) w o

theorem uScan (xs : List Nat) (n : Nat) (a : Word) :
    Runs (uLoop rev) (uState f (values xs ++ false::l) r w j o n a)
      (uState f (false::l) r w j (push (xs.flatMap (readAt rev w j)) o)
        (n+xs.length) (push (values xs) a)) (eachTime (uStep rev w j) xs) := by
  induction xs generalizing n a o with
  | nil => exact .stop rfl
  | cons i xs ih =>
    let t := values xs ++ false::l
    let b := push (readAt rev w j i) o
    let h := push (putHeader i []) (true::a)
    have g := Framed.call {f with nu := n+1,tmp := true::a} t r w i j o rev
    have e := skip .inner {f with nu := n+1} (true::a) t (putHeader j r) w b i
    have z := ih b (n+1) h
    have v : values (i::xs) = Gather.answer i ++ values xs := rfl
    rw [v,List.append_assoc,push_append,Gather.answer,List.cons_append,← putHeader_append,
      List.nil_append,List.flatMap_cons,push_append,List.length_cons,
      show n+(xs.length+1) = n+1+xs.length by omega,consTime,uStep]
    have m : push (true::putHeader i []) a = h := by simp [h,push,List.append_assoc]
    rw [m]
    exact .more rfl (.seq (.act _ _) (.seq g e)) z

theorem uRun (xs : List Nat) :
    let a := fun out => uState f (values xs ++ false::l) r w j out 0 []
    Runs (u rev) (a o) (a (push (uBits rev w xs j) o)) (uTime rev w xs j) := by
  let b := push (xs.flatMap (readAt rev w j)) o
  have g := uScan rev f l r w j o xs 0 []
  have h := closeAll {f with tmp := (values xs).reverse} (false::l) (putHeader j r) w b .u xs.length
  have z := restore .inner {f with nu := 0} (false::l) (putHeader j r) w
    (push (ending false xs.length) b) (values xs).reverse
  rw [Nat.zero_add,show push (values xs) [] = (values xs).reverse by simp [push]] at g
  rw [show push (values xs).reverse (false::l) = values xs ++ false::l by simp [push],
    List.length_reverse] at z
  rw [uBits,foldBits,push_append]
  exact .seq g (.seq h z)

end ATL.Encoding.Listed.Relation.VM.Nest
