import ATL.Encoding.RelationSplitTapes

namespace ATL.Encoding.Listed.Relation.Validation
open Forward.Physical
open Reader.Serial
open Wire.Pull.Project

/-! All connections are fixed tape assignments. A fresh bank denotes
previously unused blank tapes. Retired tapes are never inspected again.
The two model calls have separate work areas. -/
inductive State (K : Nat) where
  | reading (s : Loader.Machine K)
  | split (s : Split.System)
  | left (s : Model.System) (right mask : Tape)
  | right (left : Tape) (s : Model.System) (mask : Tape)
  | pass (left right mask : Tape)
  | reject

def startSplit (a b m : Tape) : Split.System :=
  let e := (Split.install (Split.boot {})).tapes
  ⟨.fetch .left,{e with left := a,right := b,out := m}⟩

def startModel (a : Tape) : Model.System :=
  let e := (Model.install (Model.boot [])).tapes
  ⟨.fetch .players,{e with field := a}⟩

variable {K : Nat}

def tick : State K → State K
  | .reading s =>
    if Loader.stopped s then
      match s.body.phase with
      | .fetch .done => .split (startSplit s.body.tapes.left s.body.tapes.right s.body.tapes.out)
      | _ => .reject
    else .reading (Loader.tick s)
  | .split s =>
    if Split.stopped s.phase then .left (startModel s.tapes.menu) s.tapes.bits s.tapes.out
    else .split (Split.pulse s)
  | .left s r m =>
    if Model.Checked.endPhase s.phase then
      if Model.stopped s.phase then .right s.tapes.result (startModel r) m else .reject
    else .left (Model.Checked.tick s) r m
  | .right l s m =>
    if Model.Checked.endPhase s.phase then
      if Model.stopped s.phase then .pass l s.tapes.result m else .reject
    else .right l (Model.Checked.tick s) m
  | .pass l r m => .pass l r m
  | .reject => .reject

def stopped : State K → Bool
  | .pass .. | .reject => true
  | _ => false

def run : Nat → State K → State K
  | 0,s => s
  | n+1,s => run n (tick s)

theorem plus (n m : Nat) (s : State K) : run (n+m) s = run m (run n s) := by
  induction n generalizing s with
  | zero => rw [Nat.zero_add]; rfl
  | succ n ih => rw [Nat.succ_add,run,run,ih]

theorem fixed (s : State K) (h : stopped s) (n : Nat) : run n s = s := by
  have a : tick s = s := by cases s <;> first | contradiction | rfl
  induction n with
  | zero => rfl
  | succ n ih => rw [run,a,ih]

def Within (N : Nat) (s t : State K) := ∃ i, i ≤ N ∧ run i s = t

theorem Within.more {N M : Nat} {s t : State K} (h : Within N s t) (e : N ≤ M) :
    Within M s t := by obtain ⟨i,a,b⟩ := h; exact ⟨i,by omega,b⟩

theorem Within.join {N M : Nat} {s t u : State K} (h : Within N s t) (g : Within M t u) :
    Within (N+M) s u := by
  obtain ⟨i,a,b⟩ := h
  obtain ⟨j,c,d⟩ := g
  exact ⟨i+j,by omega,by rw [plus,b,d]⟩

theorem segment {α : Type} (f : α → State K) (drive : Nat → α → α)
    (last : α → Bool) (x : α) (n N : Nat) (hn : n ≤ N)
    (zero : drive 0 x = x)
    (step : ∀ i, last (drive i x) = false → tick (f (drive i x)) = f (drive (i+1) x))
    (live : ∀ i, i < n → last (drive i x) = false) :
    Within (N+1) (f x) (tick (f (drive n x))) := by
  have a : ∀ j, j ≤ n → run j (f x) = f (drive j x) := by
    intro j h
    induction j with
    | zero => rw [zero]; rfl
    | succ j ih =>
      rw [plus j 1,ih (by omega)]
      exact step j (live j h)
  exact ⟨n+1,by omega,by rw [plus n 1,a _ (by omega)]; rfl⟩

end ATL.Encoding.Listed.Relation.Validation
