import ATL.Encoding.RelationAddressWriter
import ATL.Encoding.RelationScriptOps

/-! Address generation on the heads of two live lists. The fields
have arbitrary tails and the width has no terminator. -/
namespace ATL.Encoding.Listed.Relation.VM.Framed
open Forward Stack Script
open AddressWriter (ones)

structure Keep where
  xs : Word := []
  ys : Word := []
  tmp : Word := []
  nx : Nat := 0
  ny : Nat := 0
  nv : Nat := 0
  nu : Nat := 0

def st (f : Keep) (l r : Word) (w i j h : Nat) (o : Word) : Data :=
  {uniform [] with
    left := l, right := r, width := ones w, player := ones i, action := ones j
    spent := ones h, out := o, menu := f.xs, bits := f.ys, pending := f.tmp
    usedPlayer := ones f.nx, usedAction := ones f.ny, size := ones f.nv, dst := ones f.nu}

def ready (f : Keep) (l r : Word) (w : Nat) (o : Word) := st f l r w 0 0 0 o

def width : Cmd := .loop (fun h => h.width.isSome)
  (doOp {idle with width := .pop,spent := .push true,out := .push true})

def restore : Cmd := .loop (fun h => h.spent.isSome)
  (doOp {idle with spent := .pop,width := .push true})

def rows : Cmd := .loop (fun h => h.left == some true)
  (doOp {idle with left := .pop,player := .push true} ⋄ width ⋄ restore)

def reset : Cmd := .loop (fun h => h.player.isSome)
  (doOp {idle with player := .pop,left := .push true})

def cols : Cmd := .loop (fun h => h.right == some true)
  (doOp {idle with right := .pop,action := .push true,out := .push true})

def back : Cmd := .loop (fun h => h.action.isSome)
  (doOp {idle with action := .pop,right := .push true})

def write := emitBit false ⋄ rows ⋄ reset ⋄ cols ⋄ back ⋄ emitBit false

variable (f : Keep) (l r : Word) (w i j h : Nat) (o : Word)

theorem widthRun :
    Runs width (st f l r w i 0 h o) (st f l r 0 i 0 (h+w) (ones w ++ o)) (2*w+1) := by
  induction w generalizing h o with
  | zero => exact .stop rfl
  | succ w ih =>
    rw [show 2*(w+1)+1 = 1+1+(2*w+1) by omega,show h+w.succ = h.succ+w by omega]
    have a := ih h.succ (true::o)
    rw [ones,List.replicate_succ',List.append_assoc]
    exact .more rfl (.act _ _) a

theorem restoreRun :
    Runs restore (st f l r w i 0 h o) (st f l r (w+h) i 0 0 o) (2*h+1) := by
  induction h generalizing w with
  | zero => exact .stop rfl
  | succ h ih =>
    rw [show 2*(h+1)+1 = 1+1+(2*h+1) by omega,show w+h.succ = w.succ+h by omega]
    exact .more rfl (.act _ _) (ih w.succ)

def rowTime (w n : Nat) := (4*w+4)*n+1

theorem rowsRun (n : Nat) :
    Runs rows (st f (putHeader n l) r w i 0 0 o)
      (st f (false::l) r w (i+n) 0 0 (ones (n*w) ++ o)) (rowTime w n) := by
  induction n generalizing i o with
  | zero => simp only [Nat.zero_mul,rowTime,Nat.mul_zero]; exact .stop rfl
  | succ n ih =>
    have a := widthRun f (putHeader n l) r w (i+1) 0 o
    have b := restoreRun f (putHeader n l) r 0 (i+1) w (ones w ++ o)
    rw [Nat.zero_add] at a b
    rw [show rowTime w (n+1) = 1+(1+((2*w+1)+(2*w+1)))+rowTime w n by
      unfold rowTime; rw [Nat.mul_succ]; omega,
      show i+n.succ = i.succ+n by omega,Nat.succ_mul,ones,AddressWriter.copies,List.append_assoc]
    exact .more rfl (.seq (.act _ _) (.seq a b)) (ih i.succ _)

end ATL.Encoding.Listed.Relation.VM.Framed
