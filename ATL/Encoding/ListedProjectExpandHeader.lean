import ATL.Encoding.ListedProjectExpandControl

namespace ATL.Encoding.Listed.Wire.Pull.Project.Expand
open Forward Stack
variable {k p q : Nat}
open Engine (Deck waitOp)
open Feed (idleAux)

def base (w o : Word) (k p u q d e : Nat) : Deck Word :=
  ⟨⟨o,[],[],[],[],marks e,[],[],[],marks q⟩,Model.work w [] k p u d⟩

def work (w o : Word) (k p u d : Nat) := base w o k p u 0 d 0

def wired (f : Deck Word → Deck Word) (tag : Q → Mode) (s : Deck Word)
    (x : Local.State Q) : State :=
  (tag x.pc,f {s with data := {s.data with core := x.data}})

theorem segment (P : Local.Program Q) (embed : Local.State Q → State)
    (link : ∀ x, P.final x.pc = false → step (embed x) = embed (Local.step P x))
    {x y : Local.State Q} {n : Nat}
    (h : Local.run P n x = y ∧ ∀ i, P.final (Local.run P i x).pc = true ↔ n ≤ i) :
    run n (embed x) = embed y := by
  induction n generalizing x with
  | zero => exact congrArg embed h.1
  | succ n ih =>
    have live : P.final x.pc = false := Bool.eq_false_iff.mpr (fun e => by
      have := (h.2 0).mp e; omega)
    rw [run,link x live]
    apply ih
    refine ⟨h.1,fun i => ?_⟩
    exact (h.2 (i+1)).trans Nat.succ_le_succ_iff

theorem gaugeStep (f : Bool) (s : Deck Word) (x : Local.State Gauge.PC)
    (h : (Gauge.prog .source).final x.pc = false) :
    step (wired (gaugeWire f) (.gauge f) s x) =
      wired (gaugeWire f) (.gauge f) s (Local.step (Gauge.prog .source) x) := by
  cases f <;> simp only [step,wired,rule,h,Bool.false_eq_true,if_false,Local.step] <;> rfl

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
      (.keys,work w (push (putHeader i []) o) k p (q+i) 0) := by
  induction i generalizing q o with
  | zero => rfl
  | succ i ih =>
    rw [show putHeader i.succ [] = [true] ++ putHeader i [] from rfl,
      push_append,show q+i.succ = q.succ+i by omega]
    apply more
    exact ih (q+1) (true::o)

theorem keys (k p u q i : Nat) (w o : Word) :
    run (i+1) (.keys,base (putHeader i w) o k p u q 0 0) =
      (.gauge true .skip,base w o k p u (q+i) 0 0) := by
  induction i generalizing q with
  | zero => rfl
  | succ i ih =>
    rw [show q+i.succ = q.succ+i by omega]
    apply more
    exact ih (q+1)

theorem keyWidth (k p u q : Nat) (w o : Word) (hq : 0 < q) :
    run (Gauge.widthTime q+1) (.gauge true .skip,base w o k p u q 0 0) =
      (.gauge false .skip,base w o k p u q 0 (indexWidth q)) := by
  have t := segment (Gauge.prog .source) _ (gaugeStep true (work w o k p u 0))
    (Gauge.width .source (uniform []) q hq (by decide))
  simp only [Gauge.loadWidth,Gauge.sized,Gauge.st,Model.unary_eq] at t
  exact join t (t := 1) rfl

theorem stateWidth (k p u q e : Nat) (w o : Word) (hu : 0 < u) :
    run (Gauge.widthTime u+1) (.gauge false .skip,base w o k p u q 0 e) =
      (.point,base w o k p u q (indexWidth u) e) := by
  have t := segment (Gauge.prog .source) _ (gaugeStep false (base w o k p 0 q 0 e))
    (Gauge.width .source (uniform []) u hu (by decide))
  simp only [Gauge.loadWidth,Gauge.sized,Gauge.st,Model.unary_eq] at t
  exact join t (t := 1) rfl

end ATL.Encoding.Listed.Wire.Pull.Project.Expand
