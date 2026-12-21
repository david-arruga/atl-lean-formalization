import ATL.Encoding.ListedProjectExpandPoint

namespace ATL.Encoding.Listed.Wire.Pull.Project.Expand
open Forward Stack
variable {k p q : Nat}
open Engine (Deck waitOp)
open Feed (idleAux)

def stage (s : Deck Word) (w v : Word) (n i j : Nat) : Deck Word :=
  ⟨{s.aux with temp := v,width := marks i,mask := marks j},
    {s.data with field := w,copy := marks n}⟩

theorem refs (s : Deck Word) (x w v : Word) (n j : Nat) :
    run (x.length+1) (.refs,stage s (x++w) v n x.length j) =
      (.recover,stage s w (push x v) n 0 (j+x.length)) := by
  induction x generalizing j v with
  | nil => rfl
  | cons b x ih =>
    rw [List.length_cons,show j+x.length.succ = j.succ+x.length by omega,
      show b::x = [b]++x from rfl,push_append]
    apply more
    exact ih (b::v) (j+1)

theorem recover (s : Deck Word) (w v : Word) (n i j : Nat) :
    run (j+1) (.recover,stage s w v n i j) =
      (.split,stage s w v n (i+j) 0) := by
  induction j generalizing i with
  | zero => rfl
  | succ j ih =>
    rw [show i+j.succ = i.succ+j by omega]
    apply more
    exact ih (i+1)

def codes (xs : List (Fin q)) := xs.flatMap fun i => putIndex i []

def cost (u q : Nat) := u * (indexWidth q+1+(indexWidth q+1)+1) + 1

theorem splitRefs (s : Deck Word) (xs : List (Fin q)) (w v : Word) :
    let e := indexWidth q
    run (cost xs.length q) (.split,stage s (codes xs++w) v xs.length e 0) =
      (.flip,stage s w (push (codes xs) v) 0 e 0) := by
  dsimp only
  induction xs generalizing v with
  | nil => rw [cost,List.length_nil,Nat.zero_mul]; rfl
  | cons a xs ih =>
    have t := refs s (putIndex a []) (codes xs++w) v xs.length 0
    have r := recover s (codes xs++w) (push (putIndex a []) v) xs.length 0 (indexWidth q)
    simp only [putIndex_length,List.length_nil,Nat.add_zero,Nat.zero_add] at t r
    rw [List.length_cons,cost,Nat.succ_mul,show codes (a::xs) = putIndex a [] ++ codes xs from rfl,
      List.append_assoc,push_append]
    unfold cost at ih
    rw [show xs.length * (indexWidth q+1+(indexWidth q+1)+1) +
        (indexWidth q+1+(indexWidth q+1)+1)+1 =
        (indexWidth q+1+(indexWidth q+1))+(xs.length * (indexWidth q+1+(indexWidth q+1)+1)+1)+1 by omega]
    apply more
    exact join (join t r) (ih _)

theorem flip (s : Deck Word) (x w : Word) :
    run (x.length+1) (.flip,{s with aux := {s.aux with temp := x,refs := w}}) =
      (.next,{s with aux := {s.aux with temp := [],refs := push x w}}) := by
  induction x generalizing w with
  | nil => rfl
  | cons b x ih =>
    rw [show b::x = [b]++x from rfl,push_append]
    apply more
    exact ih (b::w)

end ATL.Encoding.Listed.Wire.Pull.Project.Expand
