import ATL.Encoding.RelationFramed

namespace ATL.Encoding.Listed.Relation.VM.Framed
open Forward Stack Script
open AddressWriter (ones)

variable (f : Keep) (l r : Word) (w i j : Nat) (o : Word)

theorem resetRun (n : Nat) :
    Runs reset (st f (putHeader n l) r w i 0 0 o)
      (ready f (putHeader (n+i) l) r w o) (2*i+1) := by
  induction i generalizing n with
  | zero => exact .stop rfl
  | succ i ih =>
    rw [show 2*(i+1)+1 = 1+1+(2*i+1) by omega,show n+i.succ = n.succ+i by omega]
    exact .more rfl (.act _ _) (ih n.succ)

theorem colsRun (n : Nat) :
    Runs cols (st f l (putHeader n r) w 0 j 0 o)
      (st f l (false::r) w 0 (j+n) 0 (ones n ++ o)) (2*n+1) := by
  induction n generalizing j o with
  | zero => exact .stop rfl
  | succ n ih =>
    rw [show 2*(n+1)+1 = 1+1+(2*n+1) by omega,show j+n.succ = j.succ+n by omega,
      ones,List.replicate_succ',List.append_assoc]
    exact .more rfl (.act _ _) (ih j.succ (true::o))

theorem backRun (n : Nat) :
    Runs back (st f l (putHeader n r) w 0 j 0 o)
      (ready f l (putHeader (n+j) r) w o) (2*j+1) := by
  induction j generalizing n with
  | zero => exact .stop rfl
  | succ j ih =>
    rw [show 2*(j+1)+1 = 1+1+(2*j+1) by omega,show n+j.succ = n.succ+j by omega]
    exact .more rfl (.act _ _) (ih n.succ)

def time (w i j : Nat) := (4*w+6)*i+4*j+6
def bits (w i j : Nat) := false :: putHeader (i*w+j) []

theorem read :
    Runs write (ready f (putHeader i l) (putHeader j r) w o)
      (ready f (putHeader i l) (putHeader j r) w (Gather.push (bits w i j) o))
      (time w i j) := by
  let a := ones (i*w) ++ false::o
  have g := rowsRun f l (putHeader j r) w 0 (false::o) i
  have b := resetRun f l (putHeader j r) w i a 0
  have c := colsRun f (putHeader i l) r w 0 a j
  have d := backRun f (putHeader i l) r w j (ones j ++ a) 0
  rw [Nat.zero_add] at g b c d
  rw [show time w i j = 1+(rowTime w i+(2*i+1+(2*j+1+(2*j+1+1)))) by
    unfold time rowTime; simp only [Nat.add_mul]; omega]
  have e : Gather.push (bits w i j) o = false::(ones j ++ a) := by
    simp only [Gather.push,bits,AddressWriter.header,ones,AddressWriter.copies,
      List.reverse_cons,List.reverse_append,List.reverse_replicate,List.reverse_nil,
      List.append_assoc,List.singleton_append,List.nil_append,a]
    rfl
  rw [e]
  exact .seq (.act _ _) (.seq g (.seq b (.seq c (.seq d (.act _ _)))))

def lookup (rev : Bool) := if rev then mirror write else write
def pair (rev : Bool) (x y : Nat) := if rev then (y,x) else (x,y)
def addrBits (rev : Bool) (w x y : Nat) := bits w (pair rev x y).1 (pair rev x y).2
def ticks (rev : Bool) (w x y : Nat) := time w (pair rev x y).1 (pair rev x y).2

theorem call (rev : Bool) :
    Runs (lookup rev) (ready f (putHeader i l) (putHeader j r) w o)
      (ready f (putHeader i l) (putHeader j r) w (Gather.push (addrBits rev w i j) o))
      (ticks rev w i j) := by
  cases rev with
  | false => exact read ..
  | true => exact reflectRun (read f r l w j i o)

end ATL.Encoding.Listed.Relation.VM.Framed
