import ATL.Encoding.ArrivalFeedWriter

/-! Ten auxiliary tapes hold the input, reference output and unary
counters. The twenty row tapes retain their positions between calls. -/
namespace ATL.Encoding.Listed.Forward.Feed
open Physical Stack

def map (f : α → β) (x : Aux α) : Aux β :=
  ⟨f x.input,f x.refs,f x.rows,f x.mask,f x.agents,f x.width,
    f x.used,f x.product,f x.temp,f x.acc⟩

def zip (f : α → β → γ) (x : Aux α) (y : Aux β) : Aux γ :=
  ⟨f x.input y.input,f x.refs y.refs,f x.rows y.rows,f x.mask y.mask,
    f x.agents y.agents,f x.width y.width,f x.used y.used,f x.product y.product,
    f x.temp y.temp,f x.acc y.acc⟩

theorem read_place (x : Aux Word) : map Physical.scan (map place x) = topAux x := by
  simp only [map,topAux,Physical.top]

theorem parallel (d : Aux Word) (a : Aux Op) :
    let s := map place d
    let t := zip Physical.move s (zip beginOp a (map Physical.scan s))
    zip Physical.move t (zip endOp a (map Physical.scan t)) = map place (applyAux d a) := by
  simp only [map,zip,applyAux,realize]

inductive Phase where
  | fetch (q : PC)
  | commit (q : PC) (a : Aux Op) (b : RowMachine.Deck Op)
  deriving Repr, DecidableEq

structure System where
  phase : Phase
  work : Aux Tape
  tapes : RowMachine.Deck Tape

def halted : Phase → Bool
  | .fetch q => q == .done
  | .commit .. => false

def pulse (m : System) : System :=
  let h := map Physical.scan m.work
  let d := RowMachine.map Physical.scan m.tapes
  match m.phase with
  | .fetch q =>
    if q == .done then m else
      let z := rule q h d
      ⟨.commit z.1 z.2.1 z.2.2,zip Physical.move m.work (zip beginOp z.2.1 h),
        RowMachine.zip Physical.move m.tapes (RowMachine.zip beginOp z.2.2 d)⟩
  | .commit q a b =>
    ⟨.fetch q,zip Physical.move m.work (zip endOp a h),RowMachine.zip Physical.move m.tapes
      (RowMachine.zip endOp b d)⟩

def install (x : State) : System :=
  ⟨.fetch x.pc,map place x.aux,RowMachine.map place x.data⟩

theorem double (x : State) : pulse (pulse (install x)) = install (step x) := by
  by_cases h : x.pc = .done
  · have g : step x = x := fixed h 1
    rw [g]
    simp [pulse,install,h]
  · let z := rule x.pc (topAux x.aux) (RowMachine.read x.data)
    have g := parallel x.aux z.2.1
    have e := RowMachine.parallel x.data z.2.2
    dsimp only [z] at g e
    rw [read_place] at g
    rw [RowMachine.read_place] at e
    simp only [pulse,install,beq_iff_eq,h,if_false,read_place,RowMachine.read_place,step,g,e]

end ATL.Encoding.Listed.Forward.Feed
