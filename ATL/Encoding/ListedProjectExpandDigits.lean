import ATL.Encoding.ListedProjectExpandSplit

namespace ATL.Encoding.Listed.Wire.Pull.Project.Expand
open Forward Stack
variable {k p q : Nat}
open Engine (Deck waitOp)
open Feed (idleAux)

open Arithmetic (predDigits pred_cost)

def digits (s : Deck Word) (w v : Word) (i j : Nat) : Deck Word :=
  {s with aux := {s.aux with refs := w,agents := v,width := marks i,mask := marks j}}

theorem index (s : Deck Word) (x w v : Word) (j : Nat) :
    run (x.length+1) (.index,digits s (x++w) v x.length j) =
      (.reset,digits s w (push x v) 0 (j+x.length)) := by
  induction x generalizing j v with
  | nil => rfl
  | cons b x ih =>
    rw [List.length_cons,show j+x.length.succ = j.succ+x.length by omega,
      show b::x = [b]++x from rfl,push_append]
    apply more
    exact ih (b::v) (j+1)

theorem reset (s : Deck Word) (w v : Word) (i j : Nat) :
    run (j+1) (.reset,digits s w v i j) =
      (.borrow true,digits s w v (i+j) 0) := by
  induction j generalizing i with
  | zero => rfl
  | succ j ih =>
    rw [show i+j.succ = i.succ+j by omega]
    apply more
    exact ih (i+1)

def pair (s : Deck Word) (v l : Word) :=
  {s with aux := {s.aux with agents := v,used := l}}

theorem sub (s : Deck Word) (u l : Word) (b : Bool) :
    let r := if b then predDigits u else (u,false,0)
    run (u.length+1) (.borrow b,pair s u l) =
      (.returnDigits r.2.1,pair s [] (push r.1 l)) := by
  dsimp only
  induction u generalizing b l with
  | nil => cases b <;> rfl
  | cons a u ih =>
    apply more
    cases b <;> cases a <;> simp only [if_true,Bool.false_eq_true,if_false,predDigits,
      push,List.reverse_cons,List.append_assoc,List.singleton_append]
    · exact ih (false::l) false
    · exact ih (true::l) false
    · exact ih (true::l) true
    · exact ih (false::l) false

theorem back (s : Deck Word) (v l : Word) (b : Bool) :
    run (l.length+1) (.returnDigits b,pair s v l) =
      (.labels b,pair s (push l v) []) := by
  induction l generalizing v with
  | nil => rfl
  | cons a l ih =>
    rw [show a::l = [a]++l from rfl,push_append]
    apply more
    exact ih (a::v)

theorem countdown (s : Deck Word) (v : Word) :
    run (v.length+1+(v.length+1)) (.borrow true,pair s v []) =
      (.labels (predDigits v).2.1,pair s (predDigits v).1 []) := by
  have t := back s [] (push (predDigits v).1 []) (predDigits v).2.1
  rw [Model.length,Model.inverse,(pred_cost v).1] at t
  exact join (sub s v [] true) t

end ATL.Encoding.Listed.Wire.Pull.Project.Expand
