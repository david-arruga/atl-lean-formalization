import ATL.Encoding.ListedProjectLink

namespace ATL.Encoding.Listed.Wire.Pull.Project.Model
open Forward Stack
variable {k p q : Nat}

def boot (w : Word) : State := (.players,work w [] 0 0 0 0)

theorem players (k i : Nat) (w o : Word) :
    run (i+1) (.players,work (putHeader i w) o k 0 0 0) =
      (.atoms,work w (push (putHeader i []) o) (k+i) 0 0 0) := by
  induction i generalizing k o with
  | zero => rfl
  | succ i ih =>
    rw [show putHeader i.succ [] = [true] ++ putHeader i [] from rfl,
      push_append,show k+i.succ = k.succ+i by omega]
    apply more
    exact ih (k+1) (true::o)

theorem atoms (k p i : Nat) (w o : Word) :
    run (i+1) (.atoms,work (putHeader i w) o k p 0 0) =
      (.states,work w (push (putHeader i []) o) k (p+i) 0 0) := by
  induction i generalizing p o with
  | zero => rfl
  | succ i ih =>
    rw [show putHeader i.succ [] = [true] ++ putHeader i [] from rfl,
      push_append,show p+i.succ = p.succ+i by omega]
    apply more
    exact ih (p+1) (true::o)

theorem states (k p q i : Nat) (w o : Word) :
    run (i+1) (.states,work (putHeader i w) o k p q 0) =
      (.gauge .skip,work w (push (putHeader i []) o) k p (q+i) 0) := by
  induction i generalizing q o with
  | zero => rfl
  | succ i ih =>
    rw [show putHeader i.succ [] = [true] ++ putHeader i [] from rfl,
      push_append,show q+i.succ = q.succ+i by omega]
    apply more
    exact ih (q+1) (true::o)

theorem gauge (k p q : Nat) (w o : Word) (hq : 0 < q) :
    run (Gauge.widthTime q+1) (.gauge .skip,work w o k p q 0) =
      (.point,work w o k p q (indexWidth q)) := by
  have t := segment (Gauge.prog .source) _ (gaugeStep (work w o k p 0 0))
    (Gauge.width .source (uniform []) q hq (by decide))
  simp only [Gauge.loadWidth,Gauge.sized,Gauge.st,unary_eq] at t
  exact join t (t := 1) rfl

def mark (w o : Word) (k p q d i : Nat) : RowMachine.Deck Word :=
  {work w o k p q d with core := {uniform [] with width := marks d,spent := marks i}}

theorem point (k p q i : Nat) (x w o : Word) :
    run (x.length+1) (.point,mark (x++w) o k p q x.length i) =
      (.restore,mark w (push x o) k p q 0 (i+x.length)) := by
  induction x generalizing i o with
  | nil => rfl
  | cons b x ih =>
    rw [List.length_cons,show i+x.length.succ = i.succ+x.length by omega,
      show b::x = [b]++x from rfl,push_append]
    apply more
    exact ih (i+1) (b::o)

theorem restore (k p q i d : Nat) (w o : Word) :
    run (d+1) (.restore,mark w o k p q i d) =
      (.loop,work w o k p q (i+d)) := by
  induction d generalizing i with
  | zero => rfl
  | succ d ih =>
    rw [show i+d.succ = i.succ+d by omega]
    apply more
    exact ih (i+1)

end ATL.Encoding.Listed.Wire.Pull.Project.Model
