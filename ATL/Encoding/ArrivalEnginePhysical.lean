import ATL.Encoding.ArrivalEngineBound

/-! Thirty simultaneous binary tapes with blank. A commit remembers only
one command per tape and the next finite control state. -/
namespace ATL.Encoding.Listed.Forward.Engine
open Physical Stack

inductive Phase where
  | fetch (q : PC)
  | commit (q : PC) (z : Deck Op)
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
  ⟨.fetch x.pc,Feed.map place x.store.aux,RowMachine.map place x.store.data⟩

theorem double (x : State) : pulse (pulse (install x)) = install (step x) := by
  by_cases h : x.pc = .done
  · have g : step x = x := fixed h 1
    rw [g]
    simp [pulse,install,h]
  · let z := rule x.pc (read x.store)
    have g := Feed.parallel x.store.aux z.2.aux
    have e := RowMachine.parallel x.store.data z.2.data
    dsimp only [z,read] at g e
    rw [Feed.read_place] at g
    rw [RowMachine.read_place] at e
    simp only [pulse,install,beq_iff_eq,h,if_false,Feed.read_place,RowMachine.read_place,
      step,read,issue,g,e]

end ATL.Encoding.Listed.Forward.Engine
