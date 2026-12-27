import ATL.Complexity.ATSDialogueTransfer

/-! MC-011 candidate. One ordinary tape, an initially empty
write-only query buffer, and a query instruction with two control
targets. An ordinary instruction can append at most one bit. A
query consumes its buffer, clears it and changes control in one
step. Queues below are the mathematical contents of this device.
The machine cannot read a queue, append an entire word at once or
retain a query after asking it. -/
namespace ATL.Complexity.ATSOracleTape
open Encoding ATSDialogue

inductive Command (n a : Nat) where
  | ordinary (i : Instruction n a) (out : Option Bool)
  | ask (negative positive : Fin n)

structure Table (n a : Nat) where
  start : Fin n
  answer : Fin n → Option Bool
  instruction : Fin n → Symbol a → Command n a

structure State (n a : Nat) where
  work : Config n a
  buffer : Word

inductive Event (S : Type) where
  | halt (b : Bool)
  | step (next : S)
  | query (w : Word) (resume : Bool → S)

variable {n a : Nat} (T : Table n a) (O : Word → Bool)

def start (w : Word) : State n a := ⟨⟨T.start,0,Machine.initialTape w⟩,[]⟩

def issue (x : State n a) : Event (State n a) :=
  let c := x.work
  match T.answer c.control with
  | some b => .halt b
  | none =>
    match T.instruction c.control (c.tape c.head) with
    | .ordinary i out =>
      .step ⟨⟨i.target,c.head+i.move.offset,
        fun j => if j = c.head then i.write else c.tape j⟩,x.buffer ++ out.toList⟩
    | .ask l r =>
      .query x.buffer fun b => ⟨{c with control := if b then r else l},[]⟩

def tick (x : State n a) : State n a :=
  match issue T x with
  | .halt _ => x
  | .step y => y
  | .query q f => f (O q)

def run (w : Word) : Nat → State n a
  | 0 => start T w
  | i+1 => tick T O (run w i)

def observe (w : Word) (t : Nat) := T.answer (run T O w t).work.control

def sent (x : State n a) :=
  match issue T x with
  | .query q _ => q.length
  | _ => 0

def written (w : Word) : Nat → Nat
  | 0 => 0
  | t+1 => written w t + sent T (run T O w t)

theorem one_bit (x : State n a) :
    sent T x + (tick T O x).buffer.length ≤ x.buffer.length+1 := by
  dsimp only [sent,tick,issue]
  cases T.answer x.work.control with
  | some => simp
  | none =>
    cases T.instruction x.work.control (x.work.tape x.work.head) with
    | ordinary i out => cases out <;> simp
    | ask => simp

theorem bandwidth (w : Word) (t : Nat) :
    written T O w t + (run T O w t).buffer.length ≤ t := by
  induction t with
  | zero => exact Nat.le_refl _
  | succ t ih =>
    rw [written,run]
    have := one_bit T O (run T O w t)
    omega

/-- Conservative extension of each ordinary deterministic machine. -/
def ordinary (M : Machine n a) : Table n a :=
  ⟨M.start,M.answer,fun u c => .ordinary (M.transition u c) none⟩

theorem ordinary_run (M : Machine n a) (w : Word) (i : Nat) :
    run (ordinary M) O w i = ⟨M.run w i,[]⟩ := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [run,ih,Machine.run]
    simp only [tick,issue,ordinary,Machine.tick]
    cases M.answer (M.run w i).control <;> rfl

theorem ordinary_observe (M : Machine n a) (w : Word) (i : Nat) :
    observe (ordinary M) O w i = M.observe w i := by
  rw [observe,ordinary_run]
  rfl

end ATL.Complexity.ATSOracleTape
