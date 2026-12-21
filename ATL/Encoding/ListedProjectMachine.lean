import ATL.Encoding.ListedProjectFrame

namespace ATL.Encoding.Listed.Wire.Pull.Project.Model
open Forward Stack
variable {k p q : Nat}

open RowMachine (Deck)
open Physical (Tape place move beginOp endOp)

inductive Phase where
  | fetch (m : Mode)
  | commit (m : Mode) (ops : Deck Op)
  deriving DecidableEq, Repr

structure System where
  phase : Phase
  tapes : Deck Tape

def stopped : Phase → Bool
  | .fetch .done => true
  | _ => false

def pulse (m : System) : System :=
  let h := RowMachine.map Physical.scan m.tapes
  match m.phase with
  | .fetch p =>
    if p == .done then m else
      let z := control p h
      ⟨.commit z.1 z.2,RowMachine.zip move m.tapes (RowMachine.zip beginOp z.2 h)⟩
  | .commit p a => ⟨.fetch p,RowMachine.zip move m.tapes (RowMachine.zip endOp a h)⟩

def install (x : State) : System := ⟨.fetch x.1,RowMachine.map place x.2⟩

theorem double (x : State) : pulse (pulse (install x)) = install (step x) := by
  by_cases h : x.1 = .done
  · have g : step x = x := stable x h 1
    rw [g]
    simp [pulse,install,h]
  · have g := RowMachine.parallel x.2 (control x.1 (RowMachine.read x.2)).2
    dsimp only at g
    rw [RowMachine.read_place] at g
    simp only [pulse,install,beq_iff_eq,h,if_false,RowMachine.read_place,step,g]

def after : Nat → System → System
  | 0,m => m
  | n+1,m => after n (pulse m)

theorem even (x : State) (n : Nat) :
    after (2*n) (install x) = install (run n x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [Nat.mul_succ,after,after,double,ih,run]

theorem successor (m : System) (n : Nat) : after (n+1) m = pulse (after n m) := by
  induction n generalizing m with
  | zero => rfl
  | succ n ih => exact ih _

theorem visible (x : State) : stopped (install x).phase = true ↔ x.1 = .done := by
  rcases x with ⟨p,d⟩; cases p <;> simp [install,stopped]

theorem observation (x : State) (n : Nat) :
    stopped (after n (install x)).phase = true ↔ (run (n/2) x).1 = .done := by
  generalize e : n/2 = j
  have h : n = 2*j ∨ n = 2*j+1 := by omega
  rcases h with rfl|rfl
  · rw [even,visible]
  · rw [successor,even]
    simp only [pulse,install]
    split
    · rename_i h
      rw [eq_of_beq h]
      exact iff_of_true rfl rfl
    · rename_i h
      exact iff_of_false (by simp [stopped]) (fun e => h (beq_iff_eq.mpr e))

theorem physical (x : Source) (ok : x.Valid) (w : Word) :
    let a := install (boot (source x ++ w))
    after (2*time x) a = install (final x w .done) ∧
    ∀ n, stopped (after n a).phase = true ↔ 2*time x ≤ n := by
  obtain ⟨h,g⟩ := first x ok w
  dsimp only
  constructor
  · rw [even,h]
  · intro n
    rw [observation,g]
    omega

end ATL.Encoding.Listed.Wire.Pull.Project.Model
