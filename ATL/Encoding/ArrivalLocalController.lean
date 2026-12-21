import ATL.Encoding.ArrivalStackUnique

/-! Reuse the same binary stacks and two-tick tape implementation for
other finite controls. Q is a parameter. Each use must exhibit its
own fixed finite set of states. -/
namespace ATL.Encoding.Listed.Forward.Local
open Stack

structure Program (Q : Type) where
  rule : Q → Bank (Option Bool) → Q × Bank Op
  final : Q → Bool

structure State (Q : Type) where
  pc : Q
  data : Bank Word
  deriving Repr, DecidableEq

variable {Q : Type} (P : Program Q)

def step (x : State Q) : State Q :=
  if P.final x.pc then x else
    let r := P.rule x.pc (Stack.top x.data)
    ⟨r.1,applyOps x.data r.2⟩

def run : Nat → State Q → State Q
  | 0,x => x
  | n+1,x => run n (step P x)

theorem add (m n : Nat) (x : State Q) :
    run P (m+n) x = run P n (run P m x) := by
  induction m generalizing x with
  | zero => rw [Nat.zero_add]; rfl
  | succ m ih => rw [Nat.succ_add,run,run,ih]

theorem fixed {x : State Q} (h : P.final x.pc = true) (n : Nat) : run P n x = x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [run,step,if_pos h,ih]

theorem extend {x y : State Q} {m n : Nat} (h : run P m x = y)
    (endAt : P.final y.pc = true) (le : m ≤ n) : run P n x = y := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le le
  rw [add,h,fixed _ endAt]

def execute : Nat → State Q → State Q
  | 0,x => x
  | n+1,x => if P.final x.pc then x else execute n (step P x)

theorem agrees (n : Nat) (x : State Q) : execute P n x = run P n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [execute]
    split
    · exact (fixed P (by assumption) _).symm
    · exact ih _

open Physical

inductive Phase (Q : Type) where
  | fetch (q : Q)
  | commit (q : Q) (cmd : Bank Op)

structure System (Q : Type) where
  phase : Phase Q
  tapes : Bank Tape

def pulse (m : System Q) : System Q :=
  let h := readAll m.tapes
  match m.phase with
  | .fetch q =>
    if P.final q then m else
      let z := P.rule q h
      ⟨.commit z.1 z.2,zipBank move m.tapes (zipBank beginOp z.2 h)⟩
  | .commit q ops => ⟨.fetch q,zipBank move m.tapes (zipBank endOp ops h)⟩

def install (x : State Q) : System Q := ⟨.fetch x.pc,mapBank place x.data⟩

def after : Nat → System Q → System Q
  | 0,m => m
  | n+1,m => after n (pulse P m)

theorem double (x : State Q) :
    pulse P (pulse P (install x)) = install (step P x) := by
  cases h : P.final x.pc with
  | true => simp [pulse,install,h,step]
  | false =>
    have e := parallel x.data (P.rule x.pc (Stack.top x.data)).2
    dsimp only at e
    rw [read_place] at e
    simp only [pulse,install,h,Bool.false_eq_true,if_false,read_place,step,e]

theorem simulation (x : State Q) (n : Nat) :
    after P (2*n) (install x) = install (run P n x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [Nat.mul_succ,after,after,double,ih,run]

end ATL.Encoding.Listed.Forward.Local
