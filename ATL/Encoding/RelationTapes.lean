import ATL.Encoding.RelationSerial

namespace ATL.Encoding.Listed.Relation.Reader.Serial.Tapes
open Forward.Stack Forward.Physical

inductive Phase where
  | fetch (p : Mode)
  | write (c : Order)
  | patch (p : Mode) (b : Bool)
  | finish (p : Mode) (b : Bool)
  deriving Repr

structure System where
  phase : Phase
  tapes : Bank Tape

def stopped : Phase → Bool
  | .fetch p => stop p
  | _ => false

/-- All four phases have finite control. No head coordinates are
available to this transition function. -/
def transition (p : Phase) (h : Bank Cell) : Phase × Bank Command :=
  match p with
  | .fetch q =>
    let c := dispatch q h
    (.write c,zipBank beginOp c.ops h)
  | .write c => (.patch c.pc c.patch,zipBank endOp c.ops h)
  | .patch q b => (.finish q b,zipBank beginOp (second b) h)
  | .finish q b => (.fetch q,zipBank endOp (second b) h)

def pulse (m : System) : System :=
  if stopped m.phase then m else
  let c := transition m.phase (readAll m.tapes)
  ⟨c.1,zipBank move m.tapes c.2⟩

def advance : Nat → System → System
  | 0,m => m
  | n+1,m => advance n (pulse m)

theorem add (n k : Nat) (m : System) :
    advance (n+k) m = advance k (advance n m) := by
  induction n generalizing m with
  | zero => rw [Nat.zero_add]; rfl
  | succ n ih => rw [Nat.succ_add,advance,advance,ih]

def install (x : Config) : System := ⟨.fetch x.pc,mapBank place x.data⟩

theorem quad (x : Config) (h : stop x.pc = false) :
    advance 4 (install x) = install (step x) := by
  let c := dispatch x.pc (top x.data)
  have f := parallel x.data c.ops
  have g := parallel (applyOps x.data c.ops) (second c.patch)
  dsimp only [c] at f g
  rw [read_place] at f g
  simp only [advance,pulse,install,stopped,h,Bool.false_eq_true,if_false,transition,
    read_place,f,g,step]

theorem mid (x : Config) (h : stop x.pc = false) (j : Nat) (hj : j < 4) :
    stopped (advance j (install x)).phase = false := by
  have d : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases d with rfl|rfl|rfl|rfl <;>
    simp only [advance,pulse,install,stopped,h,Bool.false_eq_true,if_false,transition]

theorem aligned (x : Config) (n : Nat) (live : ∀ i, i < n → stop (run i x).pc = false) :
    advance (4*n) (install x) = install (run n x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ,Nat.add_comm,add,quad x (live 0 (by omega)),run]
    exact ih _ (fun i hi => live (i+1) (by omega))

theorem early (x : Config) (n : Nat) (live : ∀ i, i < n → stop (run i x).pc = false)
    (j : Nat) (hj : j < 4*n) : stopped (advance j (install x)).phase = false := by
  have a : j/4 < n := by omega
  rw [← Nat.div_add_mod j 4,add,aligned x (j/4) (fun i hi => live i (by omega))]
  exact mid _ (live _ a) _ (by omega)

end ATL.Encoding.Listed.Relation.Reader.Serial.Tapes
