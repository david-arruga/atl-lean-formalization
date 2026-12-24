import ATL.Encoding.ArrivalCommonRadixCaptureRun

/-! One finite controller on Engine's thirty tapes. The two protected
stacks are the reversed header with identities and the reversed hits.
Only observations and commands are routed. No transition moves a word. -/
namespace ATL.Encoding.Listed.Forward.Common.Restricted.Compiler
open Stack Op Pipeline.Finite
open Engine (Deck issue waitOp)

inductive PC where
  | parse (q : Pilot.PC)
  | collect (q : Census.PC)
  | width (q : Gauge.PC)
  | identity (q : Preamble.PC)
  | dictionary (q : Join.PC)
  | targets | initial | done
  deriving Repr, DecidableEq

noncomputable instance : Cover PC where
  all := [.targets,.initial,.done] ++ Cover.all.map PC.parse ++
    Cover.all.map PC.collect ++ Cover.all.map PC.width ++
    Cover.all.map PC.identity ++ Cover.all.map PC.dictionary
  mem := by
    intro x
    cases x <;> simp only [List.mem_append]
    all_goals simp [List.mem_map,Cover.mem]

def front (f : Bank α) (i n k p d t e : α) : Deck α :=
  ⟨⟨i,f.out,n,p,k,d,e,e,e,e⟩,⟨{ f with hits := e, out := e },e,e,t,f.hits,e⟩⟩

def back (f : Bank α) (o t e : α) : Deck α :=
  ⟨⟨f.right,o,f.menu,f.usedPlayer,f.player,f.width,f.spent,f.usedAction,f.left,f.size⟩,
    ⟨{ uniform e with bits := f.bits, out := f.out },f.dst,f.action,t,f.hits,f.pending⟩⟩

def unback (h : Deck α) := { Engine.unprime h with out := h.data.core.out }

def rule : PC → Deck (Option Bool) → PC × Deck Op
  | .parse q,h =>
    if Pilot.prog.final q then (.collect .next,waitOp) else
      let z := Pilot.rule q (Engine.unpilot h)
      (.parse z.1,Engine.pilot z.2 keep)
  | .collect q,h =>
    if Capture.prog.final q then (.width .skip,waitOp) else
      let z := Capture.rule q (Engine.unprime h)
      (.collect z.1,Engine.prime z.2 keep keep keep keep keep)
  | .width q,h =>
    if (Gauge.prog .source).final q then (.identity .capacity,waitOp) else
      let z := Gauge.rule .source q (Prime.upper (Engine.unprime h))
      (.width z.1,Engine.prime (Prime.upper z.2) keep keep keep keep keep)
  | .identity q,h =>
    if Preamble.prog.final q then (.dictionary (.first .seed),waitOp) else
      let z := Preamble.rule q (Engine.unpreamble h)
      (.identity z.1,front z.2 keep keep keep keep keep keep keep)
  | .dictionary q,h =>
    if Join.prog.final q then (.targets,waitOp) else
      let z := Join.rule q (unback h)
      (.dictionary z.1,back z.2 keep keep keep)
  | .targets,h =>
    match h.data.copy with
    | none => (.initial,waitOp)
    | some b => (.targets,back { idle with out := push b } keep pop keep)
  | .initial,h =>
    match h.aux.refs with
    | none => (.done,waitOp)
    | some b => (.initial,back { idle with out := push b } pop keep keep)
  | .done,_ => (.done,waitOp)

structure State where
  pc : PC
  store : Deck Word
  deriving Repr, DecidableEq

def step (x : State) : State :=
  let z := rule x.pc (Engine.read x.store)
  ⟨z.1,issue x.store z.2⟩

def run : Nat → State → State
  | 0,x => x
  | n+1,x => run n (step x)

theorem add (m n : Nat) (x : State) :
    run (m+n) x = run n (run m x) := by
  induction m generalizing x with
  | zero => rw [Nat.zero_add]; rfl
  | succ m ih => rw [Nat.succ_add,run,run,ih]

theorem fixed {x : State} (h : x.pc = .done) (n : Nat) : run n x = x := by
  cases x with
  | mk pc d =>
    change pc = _ at h
    subst pc
    induction n with
    | zero => rfl
    | succ n ih => exact ih

theorem trace {α : Type} (embed : α → State) (path : Nat → α)
    (n : Nat) (link : ∀ i, i < n → step (embed (path i)) = embed (path (i+1))) :
    run n (embed (path 0)) = embed (path n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [add n,ih (fun i h => link i (by omega))]
    exact link n (by omega)

theorem segment {Q : Type} (P : Local.Program Q) (embed : Local.State Q → State)
    (link : ∀ x, P.final x.pc = false → step (embed x) = embed (Local.step P x))
    {x y : Local.State Q} {n : Nat}
    (h : Local.run P n x = y ∧ ∀ i, P.final (Local.run P i x).pc = true ↔ n ≤ i) :
    run n (embed x) = embed y := by
  rw [← h.1]
  apply trace embed (fun i => Local.run P i x)
  intro i lt
  have g : P.final (Local.run P i x).pc = false :=
    Bool.eq_false_iff.mpr (fun e => Nat.not_le_of_lt lt ((h.2 i).mp e))
  rw [link _ g,Local.add P i]
  rfl

end ATL.Encoding.Listed.Forward.Common.Restricted.Compiler
