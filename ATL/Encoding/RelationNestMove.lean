import ATL.Encoding.RelationClose

namespace ATL.Encoding.Listed.Relation.VM.Nest
open Forward Stack Script Framed
open Gather (push push_append)

inductive Lane where
  | inner | left | right

def get (f : Keep) : Lane → Word
  | .inner => f.tmp
  | .left => f.xs
  | .right => f.ys

def put (f : Keep) (k : Lane) (v : Word) : Keep :=
  match k with
  | .inner => {f with tmp := v}
  | .left => {f with xs := v}
  | .right => {f with ys := v}

def head : Lane → Heads → Option Bool
  | .inner,h | .left,h => h.left
  | .right,h => h.right

def log : Lane → Heads → Option Bool
  | .inner,h => h.pending
  | .left,h => h.menu
  | .right,h => h.bits

def take (k : Lane) : Cmd := .act fun h =>
  let b := (head k h).getD false
  match k with
  | .inner => {idle with left := .pop,pending := .push b}
  | .left => {idle with left := .pop,menu := .push b}
  | .right => {idle with right := .pop,bits := .push b}

def refill (k : Lane) : Cmd := .act fun h =>
  let b := (log k h).getD false
  match k with
  | .inner => {idle with left := .push b,pending := .pop}
  | .left => {idle with left := .push b,menu := .pop}
  | .right => {idle with right := .push b,bits := .pop}

def field (k : Lane) := Cmd.loop (fun h => head k h == some true) (take k) ⋄ take k
def rewind (k : Lane) := Cmd.loop (fun h => (log k h).isSome) (refill k)

def atLane (k : Lane) (f : Keep) (u l r : Word) (w : Nat) (o : Word) :=
  match k with
  | .inner | .left => Framed.ready (put f k u) l r w o
  | .right => Framed.ready (put f k u) r l w o

variable (k : Lane) (f : Keep) (u l r : Word) (w : Nat) (o : Word)

theorem shift (n : Nat) :
    Runs (.loop (fun h => head k h == some true) (take k))
      (atLane k f u (putHeader n l) r w o)
      (atLane k f (AddressWriter.ones n ++ u) (false::l) r w o) (2*n+1) := by
  induction n generalizing u with
  | zero => cases k <;> exact .stop rfl
  | succ n ih =>
    rw [show 2*(n+1)+1 = 1+1+(2*n+1) by omega,AddressWriter.ones,List.replicate_succ',
      List.append_assoc]
    have a := ih (true::u)
    cases k <;> exact .more rfl (.act _ _) a

theorem skip (n : Nat) :
    Runs (field k) (atLane k f u (putHeader n l) r w o)
      (atLane k f (push (putHeader n []) u) l r w o) (2*n+1+1) := by
  have g := shift k f u l r w o n
  have h : push (putHeader n []) u = false::(AddressWriter.ones n ++ u) := by
    simp [push,AddressWriter.header,AddressWriter.ones]
  rw [h]
  cases k <;> exact .seq g (.act _ _)

theorem restore (v : Word) :
    Runs (rewind k) (atLane k f v l r w o)
      (atLane k f [] (push v l) r w o) (2*v.length+1) := by
  induction v generalizing l with
  | nil => cases k <;> exact .stop rfl
  | cons c v ih =>
    rw [List.length_cons,show 2*(v.length+1)+1 = 1+1+(2*v.length+1) by omega]
    simp only [push,List.reverse_cons,List.append_assoc,List.singleton_append] at *
    have a := ih (c::l)
    cases k <;> exact .more rfl (.act _ _) a

end ATL.Encoding.Listed.Relation.VM.Nest
