import ATL.Encoding.RelationReader

namespace ATL.Encoding.Listed.Relation.Reader

/-- The three physical output stacks are top first. -/
structure Logs where
  left : Word := []
  mask : Word := []
  right : Word := []
  deriving Repr, DecidableEq

def save (a : Port) (w : Word) (o : Logs) : Logs :=
  match a with
  | .left => {o with left := w.reverse ++ o.left}
  | .mask => {o with mask := w.reverse ++ o.mask}
  | .right => {o with right := w.reverse ++ o.right}

@[simp] theorem save_nil (a : Port) (o : Logs) : save a [] o = o := by
  cases a <;> simp [save]

theorem save_append (a : Port) (u v : Word) (o : Logs) :
    save a (u ++ v) o = save a v (save a u o) := by
  cases a <;> simp [save]

abbrev State := Option (PC × Word × Logs)
def atPC (p : PC) (w : Word) (o : Logs) : State := some (p,w,o)

def tick : State → State
  | none => none
  | some (p,w,o) => match rule p w.head? with
    | .fail => none
    | .stay q => atPC q w o
    | .take a q => match w with
      | [] => none
      | b::u => atPC q u (save a [b] o)

def drive : Nat → State → State
  | 0,s => s
  | n+1,s => drive n (tick s)

theorem plus (n m : Nat) (s : State) : drive (n+m) s = drive m (drive n s) := by
  induction n generalizing s with
  | zero => rw [Nat.zero_add]; rfl
  | succ n ih => rw [Nat.succ_add,drive,drive,ih]

def Trace (N : Nat) (s t : State) : Prop := ∃ n, n ≤ N ∧ drive n s = t

namespace Trace
variable {s t u : State} {n m k : Nat}

theorem refl (s : State) (n : Nat) : Trace n s s := ⟨0,Nat.zero_le _,rfl⟩
theorem one (h : tick s = t) : Trace 1 s t := ⟨1,by decide,h⟩
theorem more (h : Trace n s t) (e : n ≤ k) : Trace k s t := by
  obtain ⟨i,a,b⟩ := h
  exact ⟨i,Nat.le_trans a e,b⟩
theorem join (h : Trace n s t) (g : Trace m t u) : Trace (n+m) s u := by
  obtain ⟨i,a,b⟩ := h
  obtain ⟨j,c,d⟩ := g
  exact ⟨i+j,Nat.add_le_add a c,by rw [plus,b,d]⟩
theorem next (h : tick s = t) (g : Trace n t u) : Trace (n+1) s u := by
  rw [Nat.add_comm]; exact (one h).join g
end Trace

variable {α β : Type}

def target (f : Field α) (a : Port) (exit : α → PC) (o : Logs) :
    Option (α × Word) → State
  | none => none
  | some (x,r) => atPC (exit x) r (save a (f.bits x) o)

def Reads (N : Nat) (p : PC) (w : Word) (o : Logs)
    (a : Port) (f : Field α) (exit : α → PC) :=
  Trace N (atPC p w o) (target f a exit o (f.run w).1)

theorem hit {N : Nat} {p : PC} {w : Word} {o : Logs} {a : Port} {f : Field α}
    {exit : α → PC} {x : α} {r : Word}
    (h : Reads N p w o a f exit) (e : w = f.bits x ++ r) :
    Trace N (atPC p w o) (atPC (exit x) r (save a (f.bits x) o)) := by
  unfold Reads at h
  rw [(f.exactRead ..).mpr e] at h
  exact h

theorem suffix {f : Field α} {w r : Word} {x : α} {B : Nat}
    (hw : w.length ≤ B) (e : (f.run w).1 = some (x,r)) :
    (f.bits x).length + r.length ≤ B := by
  rw [(f.exactRead ..).mp e,List.length_append] at hw
  exact hw

/-- Bind another field at a successful return. A failed prefix needs
no suffix hypothesis and no time for the continuation. -/
theorem bindRead {N M : Nat} {p : PC} {w : Word} {o : Logs} {a : Port} {f : Field α}
    {exit : α → PC} {t : State} (h : Reads N p w o a f exit)
    (bad : (f.run w).1 = none → t = none)
    (ok : ∀ x r, (f.run w).1 = some (x,r) →
      Trace M (atPC (exit x) r (save a (f.bits x) o)) t) :
    Trace (N+M) (atPC p w o) t := by
  apply Trace.join h
  cases e : (f.run w).1 with
  | none => rw [bad e]; exact Trace.refl _ _
  | some v => exact ok v.1 v.2 e

end ATL.Encoding.Listed.Relation.Reader
