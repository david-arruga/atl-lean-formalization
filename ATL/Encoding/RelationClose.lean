import ATL.Encoding.RelationFramedRead

/-! A right fold emits one neutral literal followed by one postfix gate
per visited element. A separate unary counter belongs to each loop. -/
namespace ATL.Encoding.Listed.Relation.VM.Nest
open Forward Stack Script Framed
open Gather (push push_append)

inductive Level where
  | u | v | y | x
  deriving DecidableEq, Repr

def both : Level → Bool
  | .u | .y => false
  | .v | .x => true

def set (f : Keep) (k : Level) (n : Nat) : Keep :=
  match k with
  | .u => {f with nu := n}
  | .v => {f with nv := n}
  | .y => {f with ny := n}
  | .x => {f with nx := n}

def test : Level → Heads → Bool
  | .u,h => h.dst.isSome
  | .v,h => h.size.isSome
  | .y,h => h.usedAction.isSome
  | .x,h => h.usedPlayer.isSome

def pop : Level → Bank Op
  | .u => {idle with dst := .pop}
  | .v => {idle with size := .pop}
  | .y => {idle with usedAction := .pop}
  | .x => {idle with usedPlayer := .pop}

def closeLoop (k : Level) := Cmd.loop (test k) (doOp (pop k) ⋄ gate (both k))
def close (k : Level) := lit (both k) ⋄ closeLoop k

def gates (b : Bool) : Nat → Word
  | 0 => []
  | n+1 => [true,true,false,b] ++ gates b n

def ending (b : Bool) (n : Nat) := [true,false,b] ++ gates b n

def foldBits {α : Type} (b : Bool) (f : α → Word) (xs : List α) :=
  xs.flatMap f ++ ending b xs.length

theorem snoc (b : Bool) (n : Nat) : gates b (n+1) = gates b n ++ [true,true,false,b] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    conv => lhs; rw [gates,ih,← List.append_assoc]
    rfl

theorem fold_eq {α β : Type} (d : β → Nat) (b : Bool) (f : α → Expr β) (xs : List α) :
    (Expr.fold b f xs).bits d = foldBits b (fun x => (f x).bits d) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [Expr.fold,Expr.bits,ih]
    simp only [foldBits,ending,List.flatMap_cons,List.length_cons,snoc,List.append_assoc]

variable (f : Keep) (l r : Word) (w : Nat) (o : Word) (k : Level) (n : Nat)

theorem closeRun :
    Runs (closeLoop k) (Framed.ready (set f k n) l r w o)
      (Framed.ready (set f k 0) l r w (push (gates (both k) n) o)) (6*n+1) := by
  induction n generalizing o with
  | zero => cases k <;> exact .stop rfl
  | succ n ih =>
    rw [gates,push_append,show 6*(n+1)+1 = 1+(1+4)+(6*n+1) by omega]
    have a := ih ((both k)::false::true::true::o)
    have b := writeGate (Framed.ready (set f k n) l r w o) (both k)
    cases k <;> exact .more rfl (.seq (.act _ _) b) a

theorem closeAll :
    Runs (close k) (Framed.ready (set f k n) l r w o)
      (Framed.ready (set f k 0) l r w (push (ending (both k) n) o)) (6*n+4) := by
  rw [ending,push_append,show 6*n+4 = 3+(6*n+1) by omega]
  exact .seq (writeLit _ _) (closeRun f l r w ((both k)::false::true::o) k n)

end ATL.Encoding.Listed.Relation.VM.Nest
