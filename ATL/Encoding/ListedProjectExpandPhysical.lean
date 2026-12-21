import ATL.Encoding.ListedProjectExpandFirst

namespace ATL.Encoding.Listed.Wire.Pull.Project.Expand
open Forward Stack
variable {k p q : Nat}
open Engine (Deck waitOp)
open Feed (idleAux)

open Physical (Tape place beginOp endOp)


inductive Phase where
  | fetch (q : Mode)
  | commit (q : Mode) (z : Deck Op)
  deriving Repr, DecidableEq

structure System where
  phase : Phase
  work : Feed.Aux Tape
  tapes : RowMachine.Deck Tape

def halted : Phase → Bool
  | .fetch q => q == .done
  | .commit .. => false

def pulse (m : System) : System :=
  let h := Feed.map Physical.scan m.work
  let d := RowMachine.map Physical.scan m.tapes
  match m.phase with
  | .fetch q =>
    if q == .done then m else
      let z := rule q ⟨h,d⟩
      ⟨.commit z.1 z.2,Feed.zip Physical.move m.work (Feed.zip beginOp z.2.aux h),
        RowMachine.zip Physical.move m.tapes (RowMachine.zip beginOp z.2.data d)⟩
  | .commit q z =>
    ⟨.fetch q,Feed.zip Physical.move m.work (Feed.zip endOp z.aux h),
      RowMachine.zip Physical.move m.tapes (RowMachine.zip endOp z.data d)⟩

def install (x : State) : System :=
  ⟨.fetch x.1,Feed.map place x.2.aux,RowMachine.map place x.2.data⟩

theorem double (x : State) : pulse (pulse (install x)) = install (step x) := by
  by_cases h : x.1 = .done
  · have g : step x = x := stable x h 1
    rw [g]
    simp [pulse,install,h]
  · let z := rule x.1 (Engine.read x.2)
    have g := Feed.parallel x.2.aux z.2.aux
    have e := RowMachine.parallel x.2.data z.2.data
    dsimp only [z,Engine.read] at g e
    rw [Feed.read_place] at g
    rw [RowMachine.read_place] at e
    simp only [pulse,install,beq_iff_eq,h,if_false,Feed.read_place,RowMachine.read_place,
      step,Engine.read,Engine.issue,g,e]

def after : Nat → System → System
  | 0,m => m
  | n+1,m => after n (pulse m)

theorem even (m : State) (n : Nat) :
    after (2*n) (install m) = install (run n m) := by
  induction n generalizing m with
  | zero => rfl
  | succ n ih => rw [Nat.mul_succ,after,after,double,ih,run]

theorem successor (m : System) (n : Nat) : after (n+1) m = pulse (after n m) := by
  induction n generalizing m with
  | zero => rfl
  | succ n ih => exact ih _

theorem odd (m : State) :
    halted (pulse (install m)).phase = halted (install m).phase := by
  simp only [pulse,install]
  split
  · rfl
  · rename_i h
    exact (Bool.eq_false_iff.mpr h).symm

theorem observation (m : State) (n : Nat) :
    halted (after n (install m)).phase = true ↔ (run (n/2) m).1 = .done := by
  generalize e : n/2 = j
  have h : n = 2*j ∨ n = 2*j+1 := by omega
  rcases h with rfl|rfl
  · rw [even]; simp [halted,install]
  · rw [successor,even,odd]; simp [halted,install]

theorem physical (d : Bare.Table) :
    let a := install (boot (Bare.encode d))
    after (2*time d) a = install (final d .done) ∧
    ∀ n, halted (after n a).phase = true ↔ 2*time d ≤ n := by
  dsimp only
  constructor
  · rw [even,(first d).1]
  · intro n
    rw [observation,(first d).2]
    omega

end ATL.Encoding.Listed.Wire.Pull.Project.Expand
