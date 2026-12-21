import ATL.Encoding.ArrivalRowWriter

/-! Twenty independent tapes with simultaneous moves. Each phase
sees exactly the twenty scanned symbols and a finite control. -/
namespace ATL.Encoding.Listed.Forward.RowMachine
open Physical Stack

def map (f : α → β) (d : Deck α) : Deck β :=
  ⟨mapBank f d.core,f d.labels,f d.address,f d.copy,f d.field,f d.result⟩

def zip (f : α → β → γ) (d : Deck α) (a : Deck β) : Deck γ :=
  ⟨zipBank f d.core a.core,f d.labels a.labels,f d.address a.address,
    f d.copy a.copy,f d.field a.field,f d.result a.result⟩

theorem read_place (d : Deck Word) : map Physical.scan (map place d) = read d := by
  have g := Physical.read_place d.core
  unfold readAll at g
  simp only [map,read,Physical.top,g]

theorem parallel (d : Deck Word) (a : Deck Op) :
    let s := map place d
    let t := zip move s (zip beginOp a (map Physical.scan s))
    zip move t (zip endOp a (map Physical.scan t)) = map place (issue d a) := by
  have g := Physical.parallel d.core a.core
  simp only [readAll] at g
  simp only [map,zip,issue,realize,g]

inductive Phase where
  | fetch (q : PC)
  | commit (q : PC) (a : Deck Op)
  deriving Repr, DecidableEq

structure System where
  phase : Phase
  tapes : Deck Tape

def halted : Phase → Bool
  | .fetch q => q == .done
  | .commit .. => false

def pulse (m : System) : System :=
  let h := map Physical.scan m.tapes
  match m.phase with
  | .fetch q =>
    if q == .done then m else
      let z := rule q h
      ⟨.commit z.1 z.2,zip move m.tapes (zip beginOp z.2 h)⟩
  | .commit q a => ⟨.fetch q,zip move m.tapes (zip endOp a h)⟩

def install (x : State) : System := ⟨.fetch x.pc,map place x.data⟩

theorem double (x : State) : pulse (pulse (install x)) = install (step x) := by
  by_cases h : x.pc = .done
  · have g : step x = x := fixed h 1
    rw [g]
    simp [pulse,install,h]
  · have g := parallel x.data (rule x.pc (read x.data)).2
    dsimp only at g
    rw [read_place] at g
    simp only [pulse,install,beq_iff_eq,h,if_false,read_place,step,g]

end ATL.Encoding.Listed.Forward.RowMachine
