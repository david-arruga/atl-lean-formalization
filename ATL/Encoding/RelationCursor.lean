import ATL.Encoding.RelationCellDriver

/-! A cursor holds the unread rows, the reversed consumed prefix and
a terminated unary index. Advance one complete row or rewind them all. -/
namespace ATL.Encoding.Listed.Relation.VM.Cursor
open Forward Stack Script
open Gather (push push_append values block)

def walk := Cmd.loop (fun h => h.left == some true) (Nest.take .left ⋄ Nest.advance)
def move := walk ⋄ doOp {idle with left := .pop,menu := .push false,bits := .push true}
def drop := Cmd.loop (fun h => h.bits == some true) (doOp {idle with bits := .pop})
def rewind := Nest.rewind .left ⋄ drop

def atRow (l a : Word) (n : Nat) :=
  Framed.ready {xs := a,ys := putHeader n []} l [] 0 []

variable (l a : Word) (n : Nat)

theorem walkRun (xs : List (List Nat)) :
    Runs walk (atRow (Nest.body xs ++ false::l) a n)
      (atRow (false::l) (push (Nest.body xs) a) n) (2*(Nest.body xs).length+1) := by
  induction xs generalizing a with
  | nil => exact .stop rfl
  | cons zs xs ih =>
    let t := Nest.body xs ++ false::l
    have e := Nest.advanceRun {ys := putHeader n []} t [] 0 [] zs (true::a)
    have z := ih (false::push (values zs) (true::a))
    have p : Nest.body (zs::xs) = block zs ++ Nest.body xs := rfl
    rw [p,List.length_append,List.append_assoc,push_append,Nest.blockAppend,Nest.blockPush]
    have b : (block zs).length = (values zs).length+2 := by simp [block]
    rw [b,show 2*((values zs).length+2+(Nest.body xs).length)+1 =
      1+(1+Nest.advanceTime zs)+(2*(Nest.body xs).length+1) by unfold Nest.advanceTime; omega]
    exact .more rfl (.seq (.act _ _) e) z

variable {q : Nat} (xs : List (List (Fin q)))

theorem advance :
    Runs move (atRow (Rows.record xs ++ l) a n)
      (atRow l (push (Rows.record xs) a) (n+1)) (2*(Rows.record xs).length) := by
  have g := walkRun l a n (Nest.erase xs)
  change Runs move (atRow ((Nest.body (Nest.erase xs) ++ [false]) ++ l) a n)
    (atRow l (push (Nest.body (Nest.erase xs) ++ [false]) a) (n+1))
    (2*(Nest.body (Nest.erase xs) ++ [false]).length)
  rw [List.append_assoc,List.singleton_append,push_append,List.length_append,List.length_cons,
    List.length_nil,show 2*((Nest.body (Nest.erase xs)).length+(0+1)) =
      2*(Nest.body (Nest.erase xs)).length+1+1 by omega]
  exact .seq g (.act _ _)

theorem clear :
    Runs drop (atRow l [] n) (atRow l [] 0) (2*n+1) := by
  induction n with
  | zero => exact .stop rfl
  | succ n ih =>
    rw [show 2*(n+1)+1 = 1+1+(2*n+1) by omega]
    exact .more rfl (.act _ _) ih

theorem restore :
    Runs rewind (atRow l a n) (atRow (push a l) [] 0) (2*a.length+1+(2*n+1)) :=
  .seq (Nest.restore .left {ys := putHeader n []} l [] 0 [] a) (clear (push a l) n)

structure Pos where
  rows : Physical.Tape
  log : Physical.Tape
  index : Physical.Tape

def pos (l a : Word) (n : Nat) : Pos :=
  ⟨Physical.place l,Physical.place a,Cell.idx n⟩

def launch (s : Cmd) (c : Pos) : Cell.System s :=
  ⟨.fetch (Script.pc (Script.code s) 0),{Rows.blank with left := c.rows,menu := c.log,bits := c.index}⟩

def project {s : Cmd} (y : Cell.System s) : Pos :=
  ⟨y.tapes.left,y.tapes.menu,y.tapes.bits⟩

def moveTime := 2*(2*(Rows.record xs).length+1)
def resetTime (a : Word) (n : Nat) := 2*(2*a.length+1+(2*n+1)+1)

theorem next :
    (Cell.device move).First (launch move (pos (Rows.record xs ++ l) a n)) (moveTime xs)
      (Local.install (exitAt move (atRow l (push (Rows.record xs) a) (n+1)))) :=
  Script.physical (advance l a n xs)

theorem reset :
    (Cell.device rewind).First (launch rewind (pos l a n)) (resetTime a n)
      (Local.install (exitAt rewind (atRow (push a l) [] 0))) :=
  Script.physical (restore l a n)

end ATL.Encoding.Listed.Relation.VM.Cursor
