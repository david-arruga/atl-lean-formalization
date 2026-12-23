import ATL.Encoding.ArrivalCommonClock

/-! A single physical run from the ordinary pointed game. Fourteen
additional work tapes stay blank while the original thirty run. The
handoff changes only finite control. The original model output tape
becomes the right stack of the compression stage. -/
namespace ATL.Encoding.Listed.Forward.Common.Pipeline
open Physical

structure Side where
  menu : Physical.Tape
  left : Physical.Tape
  width : Physical.Tape
  spent : Physical.Tape
  player : Physical.Tape
  usedPlayer : Physical.Tape
  action : Physical.Tape
  usedAction : Physical.Tape
  size : Physical.Tape
  pending : Physical.Tape
  bits : Physical.Tape
  dst : Physical.Tape
  hits : Physical.Tape
  out : Physical.Tape

def side (s : Stack.Bank Physical.Tape) : Side :=
  ⟨s.menu,s.left,s.width,s.spent,s.player,s.usedPlayer,s.action,s.usedAction,
    s.size,s.pending,s.bits,s.dst,s.hits,s.out⟩

def join (s : Side) (t : Physical.Tape) : Stack.Bank Physical.Tape :=
  ⟨s.menu,s.left,t,s.width,s.spent,s.player,s.usedPlayer,s.action,s.usedAction,
    s.size,s.pending,s.bits,s.dst,s.hits,s.out⟩

def blank := side (Stack.uniform (place []))

structure System where
  upstream : Gate.System 1 0
  extras : Side
  phase : Option (Local.Phase Writer.PC)

def start (w : Word) : System := ⟨Gate.source w,blank,none⟩

def view (x : System) (q : Local.Phase Writer.PC) : Local.System Writer.PC :=
  ⟨q,join x.extras x.upstream.back.work.input⟩

def store (a : Gate.System 1 0) (m : Local.System Writer.PC) : System :=
  ⟨{a with back := Gate.replace a.back m.tapes.right},side m.tapes,some m.phase⟩

def tick (x : System) : System :=
  match x.phase with
  | none =>
    if Gate.answer x.upstream == some true then
      {x with phase := some (.fetch .players)}
    else {x with upstream := Gate.tick Gate.reader x.upstream}
  | some q => store x.upstream (Local.pulse Writer.prog (view x q))

def halted (x : System) : Bool :=
  match x.phase with
  | none => false
  | some q => Local.stopped Writer.prog q

def run : Nat → System → System
  | 0,x => x
  | n+1,x => run n (tick x)

theorem add (m n : Nat) (x : System) : run (m+n) x = run n (run m x) := by
  induction m generalizing x with
  | zero => rw [Nat.zero_add]; rfl
  | succ m ih => rw [Nat.succ_add,run,ih]; rfl

theorem upstream (g : Bare.Game) (i : Nat) (hi : i ≤ Gate.time (Bare.attach g)) :
    run i (start (Bare.bits g)) =
      ⟨Gate.run Gate.reader i (Gate.source (Bare.bits g)),blank,none⟩ := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [add i,ih (by omega),Gate.add _ i]
    have h := (Bare.comparison g).2.1 i hi
    rw [run,run]
    simp only [tick,h,reduceCtorEq,beq_iff_eq,if_false]
    rfl

theorem switch (a : Gate.System 1 0) (w : Word) (stop : Gate.answer a = some true)
    (tape : a.back.work.input = place w) :
    tick ⟨a,blank,none⟩ = store a (Local.install (Writer.boot w)) := by
  simp only [tick,stop,beq_self_eq_true,if_true]
  change (⟨a,blank,some (.fetch .players)⟩ : System) =
    ⟨{a with back := Gate.replace a.back (place w)},blank,some (.fetch .players)⟩
  rw [← tape]
  rfl

theorem handoff (g : Bare.Game) :
    let a := Gate.run Gate.reader (Gate.time (Bare.attach g)) (Gate.source (Bare.bits g))
    run (Gate.time (Bare.attach g) + 1) (start (Bare.bits g)) =
      store a (Local.install (Writer.boot (Bare.encode (Bare.table g)))) := by
  intro a
  have stop : Gate.answer a = some true := (Bare.comparison g).1
  have tape : a.back.work.input = place (Bare.encode (Bare.table g)) :=
    (Bare.comparison g).2.2.1
  rw [add,upstream _ _ (Nat.le_refl _)]
  exact switch a _ stop tape

theorem downstream (a : Gate.System 1 0) (m : Local.System Writer.PC) (n : Nat) :
    run n (store a m) = store a (Local.after Writer.prog n m) := by
  induction n generalizing m with
  | zero => rfl
  | succ n ih =>
    rw [run,Local.after]
    exact ih (Local.pulse Writer.prog m)

def time (g : Bare.Game) := Gate.time (Bare.attach g) + 1 + Writer.ticks (Bare.table g)

theorem physical (g : Bare.Game) :
    let x := start (Bare.bits g)
    (run (time g) x).extras.hits = place (encode (compact g)) ∧
      ∀ n, halted (run n x) = true ↔ time g ≤ n := by
  intro x
  have y := Writer.transfer (Bare.table g) []
  rw [List.append_nil] at y
  constructor
  · unfold x time
    rw [add,handoff,downstream]
    exact y.1
  · intro n
    by_cases h : n ≤ Gate.time (Bare.attach g)
    · unfold x time
      rw [upstream g n h]
      simp [halted]
      omega
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le
        (show Gate.time (Bare.attach g) + 1 ≤ n by omega)
      unfold x time
      rw [add,handoff,downstream,Nat.add_le_add_iff_left]
      exact y.2.2.1 j

end ATL.Encoding.Listed.Forward.Common.Pipeline
