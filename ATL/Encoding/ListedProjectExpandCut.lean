import ATL.Encoding.ListedProjectExpandDigits

namespace ATL.Encoding.Listed.Wire.Pull.Project.Expand
open Forward Stack
variable {k p q : Nat}
open Engine (Deck waitOp)
open Feed (idleAux)

variable (a : Feed.Aux Word) (f : Bool)

theorem labels (a : Feed.Aux Word) (f : Bool) (x w o : Word) (k n d i : Nat) :
    run (x.length+1) (.labels f,⟨a,Model.mark (x++w) o k x.length n d i⟩) =
      (.back f,⟨a,Model.mark w (push x o) k 0 n d (i+x.length)⟩) := by
  induction x generalizing o i with
  | nil => rfl
  | cons b x ih =>
    rw [List.length_cons,show i+x.length.succ = i.succ+x.length by omega,
      show b::x = [b]++x from rfl,push_append]
    apply more
    exact ih (b::o) (i+1)

theorem refillLabels (a : Feed.Aux Word) (f : Bool) (k n d p i : Nat) (w o : Word) :
    run (i+1) (.back f,⟨a,Model.mark w o k p n d i⟩) = (.count f,⟨a,Model.work w o k (p+i) n d⟩) := by
  induction i generalizing p with
  | zero => rfl
  | succ i ih =>
    rw [show p+i.succ = p.succ+i by omega]
    apply more
    exact ih (p+1)

theorem count (a : Feed.Aux Word) (f : Bool) (s : RowMachine.Deck Word) (k i : Nat) :
    run (k+1) (.count f,⟨a,Model.scratch s k i i⟩) = (.refill f,⟨a,Model.scratch s 0 (i+k) (i+k)⟩) := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    rw [show i+k.succ = i.succ+k by omega]
    apply more
    exact ih (i+1)

theorem refill (a : Feed.Aux Word) (f : Bool) (s : RowMachine.Deck Word) (k i j : Nat) :
    run (i+1) (.refill f,⟨a,Model.scratch s k i j⟩) = (.cut f (.fetch .load),⟨a,Model.scratch s (k+i) 0 j⟩) := by
  induction i generalizing k with
  | zero => rfl
  | succ i ih =>
    rw [show k+i.succ = k.succ+i by omega]
    apply more
    exact ih (k+1)

def cutWire (s : Deck Word) := {s with data := Model.cutWire s.data}

theorem cutStep (f : Bool) (s : Deck Word) (x : Prep.State) (h : Cut.prog.final x.pc = false) :
    step (wired cutWire (.cut f) s x) = wired cutWire (.cut f) s (Local.step Cut.prog x) := by
  simp only [step,wired,rule,cutWire,Model.invoke,h,Bool.false_eq_true,if_false,Local.step]
  rfl

theorem cut (r : Row k p q) (w o : Word) (n : Nat) :
    run (Model.cutTime r) (.count f,⟨a,Model.work (Batch.menus r ++ w) o k p n (indexWidth q)⟩) =
      (.menus f,⟨a,Model.pair r w o n⟩) := by
  let s := Model.work (Batch.menus r ++ w) o k p n (indexWidth q)
  have x := count a f s k 0
  have y := refill a f s 0 k k
  rw [Nat.zero_add] at x y
  have h := segment Cut.prog _ (cutStep f ⟨a,Model.work [] o k p n 0⟩) (Cut.first r w)
  exact join (join (join x y) h) (t := 1) rfl

end ATL.Encoding.Listed.Wire.Pull.Project.Expand
