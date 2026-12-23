import ATL.Encoding.ArrivalCommonDictionary

/-! Simultaneous integer tapes. A pending phase stores a program counter
and thirteen finite operations. No counter value or input word enters
control. A pending write is never a halt. -/
namespace ATL.Encoding.Listed.Forward.Common.Scanner
open Physical Stack
variable {k p u : Nat}

inductive Phase where
  | fetch (q : PC)
  | commit (q : PC) (ops : Bank Op)
  deriving Repr, DecidableEq

structure System where
  phase : Phase
  tapes : Bank Physical.Tape

def halted : Phase → Bool
  | .fetch q => q == .done
  | .commit .. => false

def pulse (m : System) : System :=
  let v := map Physical.scan m.tapes
  match m.phase with
  | .fetch q =>
    if q == .done then m else
      let z := rule q v
      ⟨.commit z.1 z.2,zip Physical.move m.tapes (zip beginOp z.2 v)⟩
  | .commit q ops =>
    ⟨.fetch q,zip Physical.move m.tapes (zip endOp ops v)⟩

def install (x : State) : System := ⟨.fetch x.pc,map place x.store⟩

theorem parallel (d : Bank Word) (ops : Bank Op) :
    let s := map place d
    let t := zip Physical.move s (zip beginOp ops (map Physical.scan s))
    zip Physical.move t (zip endOp ops (map Physical.scan t)) =
      map place (zip Stack.update ops d) := by
  simp only [map,zip,realize]

theorem read_place (d : Bank Word) :
    map Physical.scan (map place d) = map List.head? d := by
  simp only [map,Physical.top]

theorem double (x : State) : pulse (pulse (install x)) = install (step x) := by
  by_cases h : x.pc = .done
  · have g : step x = x := fixed h 1
    rw [g]
    simp [pulse,install,h]
  · have g := parallel x.store (rule x.pc (map List.head? x.store)).2
    dsimp only at g
    rw [read_place] at g
    simp only [pulse,install,beq_iff_eq,h,if_false,read_place,step,g]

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
    halted (after n (install m)).phase = true ↔ (run (n/2) m).pc = .done := by
  generalize e : n/2 = j
  have h : n = 2*j ∨ n = 2*j+1 := by omega
  rcases h with rfl|rfl
  · rw [even]; simp [halted,install]
  · rw [successor,even,odd]; simp [halted,install]

def ticks (rs : List (Row k p u)) := 2 * (time rs + 1)

def boot (k p u n : Nat) (i o : Word) := install (boundary k p u n i o)

def result (k p u : Nat) (s o : Word) := install (boundary k p u 0 s o .done)

def First (m : System) (t : Nat) (y : System) : Prop :=
  after t m = y ∧ ∀ n, halted (after n m).phase = true ↔ t ≤ n

theorem physical (rs : List (Row k p u)) (s o : Word) :
    First (boot k p u rs.length (rs.flatMap ordinary ++ s) o) (ticks rs)
      (result k p u s (rs.reverse.flatMap compact ++ o)) := by
  unfold First boot ticks result
  constructor
  · rw [even,(first rs s o).1]
  · intro n
    rw [observation,(first rs s o).2]
    omega

/-- Agreement uses the actual fields and the entire tape configuration,
including the restored counters, untouched suffix and old output. -/
theorem one (r : Row k p u) (hp : 0 < p) (s o : Word) :
    let i := (RowPass.inputField k p u hp).bits r ++ s
    let y := (RowPass.outputField k p u hp).bits (pack r) ++ o
    First (boot k p u 1 i o) (2 * (rowTime r + 1)) (result k p u s y) ∧
      RowPass.run k p u hp i o = some (s,y) := by
  refine ⟨?_,RowPass.exact r hp s o⟩
  simpa [ticks,time,ordinary_eq r hp,compact_eq r hp] using physical [r] s o

theorem full (d : Bare.Table) (s o : Word) :
    let k := d.players.val
    let p := d.atoms.val
    let u := d.states.val
    let rs := RowPass.tableRows d
    let i := (Shared.dictionary d.players d.atoms d.states d.keys).bits d.dict ++ s
    let y := (rs.reverse.flatMap fun r =>
      (RowPass.outputField k p u d.atoms.property).bits (pack r)) ++ o
    First (boot k p u d.keys.val i o) (ticks rs) (result k p u s y) ∧
      RowPass.runList k p u d.atoms.property rs i o = some (s,y) := by
  refine ⟨?_,RowPass.exact_dictionary d s o⟩
  have g := physical (RowPass.tableRows d) s o
  rw [RowPass.table_input,show (RowPass.tableRows d).length = d.keys.val by
    simp [RowPass.tableRows]] at *
  have eq : @compact d.players.val d.atoms.val d.states.val =
      fun r => (RowPass.outputField _ _ _ d.atoms.property).bits (pack r) :=
    funext fun r => compact_eq r d.atoms.property
  rw [eq] at g
  exact g

end ATL.Encoding.Listed.Forward.Common.Scanner
